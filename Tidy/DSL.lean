import Lean
import Tidy.Core
/-!
# dplyr syntax

`df |> verb(...)` (or `%>%`) looks up the columns of `df`, binds the ones you mention as variables, and
calls the matching function from `Tidy.Core`. Unknown columns are compile errors.

As in dplyr, a column hides a local variable with the same name.
-/
namespace Tidy
open Lean Meta Elab Term

/-! ## Grammar -/

declare_syntax_cat tidy_verb (behavior := both)
declare_syntax_cat tidy_sort (behavior := both)
syntax tidy_binding := ident " = " term
syntax tidy_cols := &"c" "(" ident,+ ")"

syntax &"desc" "(" term ")" : tidy_sort
syntax (priority := low) term : tidy_sort

syntax &"filter" "(" term,+ ")" : tidy_verb
syntax &"select" "(" ident,+ ")" : tidy_verb
syntax &"select" "(" "-" tidy_cols ")" : tidy_verb
syntax &"mutate" "(" tidy_binding,+ ")" : tidy_verb
syntax &"rename" "(" ident " = " ident ")" : tidy_verb
syntax &"arrange" "(" tidy_sort,+ ")" : tidy_verb
syntax &"pull" "(" ident ")" : tidy_verb
syntax &"group_by" "(" ident,+ ")" : tidy_verb
syntax &"summarise" "(" tidy_binding,+ ")" : tidy_verb
syntax &"pivot_longer" "(" tidy_cols ", " &"names_to" " = " str ", " &"values_to" " = " str ")" :
  tidy_verb
syntax &"pivot_wider" "(" &"names_from" " = " ident ", " &"values_from" " = " ident ", "
  &"names" " = " tidy_cols ")" : tidy_verb

syntax:1 (name := tidyPipe) term:1 ppLine " %>% " tidy_verb : term

/-- Lean's own pipe works too. `x |> f` with an ordinary function `f` keeps its usual meaning. -/
syntax:min (name := tidyLeanPipe) term:min ppLine " |> " tidy_verb : term
macro_rules (kind := tidyLeanPipe)
  | `($df:term |> $v:tidy_verb) => `($df %>% $v)

/-- `tribble { id : Nat, name : String; 1, "a"; 2, "b" }` -/
syntax (name := tribbleLit) "tribble " "{" (ident " : " term),+ (";" term,+)* "}" : term

/-- The number of rows in the current group. Only inside `summarise`. -/
syntax (name := groupSize) "n()" : term

/-! ## Reading a schema out of a type -/

/-- Column names and types, known at compile time. -/
abbrev Cols := Array (String × Expr)

partial def readSchema (e : Expr) : MetaM Cols := do
  let e ← whnf e
  match e.getAppFnArgs with
  | (``List.nil, _) => return #[]
  | (``List.cons, #[_, hd, tl]) =>
    let (``Prod.mk, #[_, _, n, τ]) := (← whnf hd).getAppFnArgs
      | throwError "tidy: this column is not known at compile time: {hd}"
    let .lit (.strVal n) ← whnf n
      | throwError "tidy: this column name is not a literal: {n}"
    return #[(n, τ)] ++ (← readSchema tl)
  | _ => throwError "tidy: `%>%` needs a concrete schema, got {e}.\n\
      In code generic over the schema, call the functions in `Tidy.Core` directly."

def checkDistinct (cols : Cols) : MetaM Unit := do
  let names := cols.map (·.1)
  for h : i in [0:names.size] do
    if (names.extract 0 i).contains names[i] then
      throwError "tidy: duplicate column '{names[i]}'"

def mkSchema (cols : Cols) : MetaM Expr := do
  checkDistinct cols
  let pair := mkApp2 (Lean.mkConst ``Prod [0, 1]) (Lean.mkConst ``String) (mkSort 1)
  mkListLit pair (← cols.toList.mapM fun (n, τ) => mkAppM ``Prod.mk #[mkStrLit n, τ])

def nameOf (x : Ident) : String := x.getId.eraseMacroScopes.toString

def lookup (cols : Cols) (x : Ident) : TermElabM (String × Expr) := do
  let some c := cols.find? (·.1 == nameOf x)
    | throwErrorAt x "tidy: no column '{nameOf x}'. Columns: {cols.toList.map (·.1)}"
  return c

/-- The columns mentioned in `body`. `x.abs` is one token, so compare its first component. -/
partial def mentioned (cols : Cols) (body : Syntax) : Cols :=
  let rec roots (stx : Syntax) : Array String :=
    match stx with
    | .ident _ _ x _ => #[x.eraseMacroScopes.getRoot.toString]
    | .node _ _ args => args.flatMap roots
    | _ => #[]
  let used := roots body
  cols.filter fun c => used.contains c.1

/-! ## Elaboration -/

/-- Elaborate completely, so that the type can be inspected. -/
def elabClosed (stx : Term) (type? : Option Expr := none) : TermElabM Expr := do
  let e ← elabTermEnsuringType stx type?
  synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  if e.hasSyntheticSorry then throwAbortTerm
  return e

/-- `fun r => body`, where each mentioned column is replaced by `get "col" r`. -/
def withColumns (rowType : Expr) (cols : Cols) (get : Name) (body : Term) (type? : Option Expr) :
    TermElabM Expr :=
  withLocalDeclD `r rowType fun r => do
    let used := mentioned cols body
    let rec go (i : Nat) (vars vals : Array Expr) : TermElabM Expr := do
      if h : i < used.size then
        let (n, _) := used[i]
        let val ← if get == ``Row.get then
            mkAppOptM get #[← mkSchema cols, none, mkStrLit n, none, r]
          else mkAppOptM get #[none, none, none, r, mkStrLit n, none]
        withLetDecl (.mkSimple n) (← inferType val) val fun x => go (i + 1) (vars.push x) (vals.push val)
      else
        let e ← elabClosed body type?
        mkLambdaFVars #[r] ((← instantiateMVars e).replaceFVars vars vals)
    go 0 #[] #[]

def rowOf (cols : Cols) : MetaM Expr := return mkApp (Lean.mkConst ``Row) (← mkSchema cols)

/-- Give a result its schema written out in full, checking that it agrees with the inferred one. -/
def withSchema (e : Expr) (cols : Cols) : MetaM Expr := do
  let type := mkApp (Lean.mkConst ``DataFrame) (← mkSchema cols)
  unless ← isDefEq (← inferType e) type do
    throwError "tidy: internal error, expected {type} but got {← inferType e}"
  mkExpectedTypeHint e type

def strList (xs : Array String) : MetaM Expr :=
  mkListLit (Lean.mkConst ``String) (xs.toList.map mkStrLit)

def colsOf : TSyntax ``tidy_cols → TermElabM (Array Ident)
  | `(tidy_cols| c($xs,*)) => return xs.getElems
  | _ => throwUnsupportedSyntax

def without (cols : Cols) (names : Array String) : Cols := cols.filter (!names.contains ·.1)

/-- The verbs that act on an ungrouped data frame. -/
def elabVerb (df : Expr) (cols : Cols) (verb : TSyntax `tidy_verb) : TermElabM Expr := do
  let row ← rowOf cols
  match verb with
  | `(tidy_verb| filter($ps,*)) =>
    ps.getElems.foldlM (init := df) fun df p => do
      withSchema (← mkAppM ``DataFrame.filter
        #[df, ← withColumns row cols ``Row.get p (some (Lean.mkConst ``Bool))]) cols
  | `(tidy_verb| select($xs,*)) => select (← xs.getElems.mapM (lookup cols))
  | `(tidy_verb| select(-$cs)) =>
    let drop ← (← colsOf cs).mapM (lookup cols)
    select (without cols (drop.map (·.1)))
  | `(tidy_verb| mutate($bs,*)) =>
    let mut df := df
    let mut cols := cols
    for b in bs.getElems do
      let `(tidy_binding| $x = $e) := b | throwUnsupportedSyntax
      let f ← withColumns (← rowOf cols) cols ``Row.get e none
      let τ ← resultType f
      let n := nameOf x
      if cols.any (·.1 == n) then
        df ← mkAppOptM ``DataFrame.replace
          #[none, none, none, df, mkStrLit n, mkStrLit n, none, f]
        cols := cols.map fun c => if c.1 == n then (n, τ) else c
      else
        df ← mkAppM ``DataFrame.mutate #[df, mkStrLit n, f]
        cols := cols.push (n, τ)
      df ← withSchema df cols
    return df
  | `(tidy_verb| rename($new = $old)) =>
    let (n, _) ← lookup cols old
    let get ← withColumns row cols ``Row.get old none
    let e ← mkAppOptM ``DataFrame.replace
      #[none, none, none, df, mkStrLit n, mkStrLit (nameOf new), none, get]
    withSchema e (cols.map fun c => if c.1 == n then (nameOf new, c.2) else c)
  | `(tidy_verb| arrange($ks,*)) =>
    let cmps ← ks.getElems.mapM fun k => do
      let (key, flip) ← match k with
        | `(tidy_sort| desc($e)) => pure (e, true)
        | `(tidy_sort| $e:term) => pure (e, false)
        | _ => throwUnsupportedSyntax
      let key ← withColumns row cols ``Row.get key none
      let cmp ← mkAppM ``compareOn #[key]
      if flip then
        withLocalDeclD `a row fun a => withLocalDeclD `b row fun b => do
          mkLambdaFVars #[a, b] (mkApp2 cmp b a).headBeta
      else pure cmp
    let cmp ← cmps.pop.foldrM (init := cmps.back!) fun c acc => mkAppM ``compareLex #[c, acc]
    withSchema (← mkAppM ``DataFrame.arrange #[df, cmp]) cols
  | `(tidy_verb| pull($x)) =>
    mkAppOptM ``DataFrame.pull #[none, none, df, mkStrLit (← lookup cols x).1, none]
  | `(tidy_verb| group_by($xs,*)) =>
    let key ← mkSchema (← xs.getElems.mapM (lookup cols))
    mkAppOptM ``DataFrame.groupBy #[none, df, key, none, none]
  | `(tidy_verb| summarise($_,*)) => throwError "tidy: `summarise` needs a `group_by` before it"
  | `(tidy_verb| pivot_longer($cs, names_to = $a, values_to = $b)) =>
    let block ← (← colsOf cs).mapM (lookup cols)
    checkDistinct block
    let σ := block[0]!.2
    for (n, τ) in block do
      unless ← isDefEq τ σ do
        throwErrorAt cs "tidy: pivoted columns must share a type: '{block[0]!.1}' is {σ}, '{n}' is {τ}"
    let names := block.map (·.1)
    let keep := without cols names
    let e ← mkAppOptM ``DataFrame.pivotLonger #[none, df, ← mkSchema keep, σ, ← strList names,
      mkStrLit a.getString, mkStrLit b.getString, none, none]
    withSchema e (keep ++ #[(a.getString, Lean.mkConst ``String), (b.getString, σ)])
  | `(tidy_verb| pivot_wider(names_from = $a, values_from = $b, names = $cs)) =>
    let (a', τ) ← lookup cols a
    unless ← isDefEq τ (Lean.mkConst ``String) do
      throwErrorAt a "tidy: names_from must be a String column, '{a'}' is {τ}"
    let (b', σ) ← lookup cols b
    let names := (← colsOf cs).map nameOf
    let keep := without cols #[a', b']
    let e ← mkAppOptM ``DataFrame.pivotWider #[none, none, df, ← mkSchema keep, mkStrLit a',
      mkStrLit b', ← strList names, none, none, none, none]
    let out := mkApp (Lean.mkConst ``DataFrame) (← mkSchema (keep ++ names.map (·, σ)))
    let type ← mkAppM ``Except #[Lean.mkConst ``String, out]
    unless ← isDefEq (← inferType e) type do
      throwError "tidy: internal error, expected {type} but got {← inferType e}"
    mkExpectedTypeHint e type
  | _ => throwUnsupportedSyntax
where
  select (keep : Cols) : TermElabM Expr := do
    withSchema (← mkAppOptM ``DataFrame.select #[none, df, ← mkSchema keep, none]) keep
  resultType (f : Expr) : MetaM Expr := do
    let .forallE _ _ τ _ ← instantiateMVars (← inferType f) | unreachable!
    if τ.hasLooseBVars then throwError "tidy: a column's type cannot depend on the row"
    return τ

/-- Inside `summarise`, each column is a `Column`, and `n()` is the group size. -/
def elabSummarise (g k s : Expr) (bs : Array (TSyntax ``tidy_binding)) : TermElabM Expr := do
  let keyCols ← readSchema k
  let cols ← readSchema s
  let groupType := mkApp2 (Lean.mkConst ``Group) k s
  let mut fs := #[]
  let mut new : Cols := #[]
  for b in bs do
    let `(tidy_binding| $x = $e) := b | throwUnsupportedSyntax
    let f ← withColumns groupType cols ``Group.col e none
    let .forallE _ _ τ _ ← instantiateMVars (← inferType f) | unreachable!
    fs := fs.push f
    new := new.push (nameOf x, τ)
  let f ← withLocalDeclD `g groupType fun i => do
    let row ← fs.foldrM (init := Lean.mkConst ``Unit.unit) fun f acc =>
      mkAppM ``Prod.mk #[(mkApp f i).headBeta, acc]
    mkLambdaFVars #[i] row
  let e ← mkAppOptM ``Grouped.summarise #[none, none, ← mkSchema new, g, f]
  withSchema e (keyCols ++ new)

@[term_elab groupSize] def elabGroupSize : TermElab := fun _ _ => do
  for d in ← getLCtx do
    if (← instantiateMVars d.type).isAppOf ``Group then
      return ← mkAppM ``List.length #[← mkAppM ``Group.rows #[d.toExpr]]
  throwError "tidy: `n()` only makes sense inside `summarise`"

partial def elabPipe (lhs : Expr) (verb : TSyntax `tidy_verb) : TermElabM Expr := do
  let type ← whnf (← instantiateMVars (← inferType lhs))
  match type.getAppFnArgs with
  | (``DataFrame, #[s]) => elabVerb lhs (← readSchema s) verb
  | (``Grouped, #[k, s]) =>
    let `(tidy_verb| summarise($bs,*)) := verb
      | throwError "tidy: only `summarise` can follow `group_by`"
    elabSummarise lhs k s bs.getElems
  | (``Except, #[ε, α]) =>
    -- After a verb that can fail, keep going inside the `Except` monad.
    let f ← withLocalDeclD `df α fun df => do mkLambdaFVars #[df] (← elabPipe df verb)
    let .forallE _ _ β _ ← inferType f | unreachable!
    if (← whnfR β).isAppOf ``Except then mkAppM ``Except.bind #[lhs, f]
    else mkAppOptM ``Except.map #[ε, none, none, f, lhs]
  | _ => throwError "tidy: the left of `%>%` must be a DataFrame, got {type}"

@[term_elab tidyPipe] def elabTidyPipe : TermElab := fun stx type? => do
  let `($lhs:term %>% $verb:tidy_verb) := stx | throwUnsupportedSyntax
  let e ← elabPipe (← elabClosed lhs) verb
  match type? with
  | some type => ensureHasType type e
  | none => return e

@[term_elab tribbleLit] def elabTribble : TermElab := fun stx _ => do
  let `(tribble { $[$xs:ident : $τs:term],* $[; $rows:term,*]* }) := stx | throwUnsupportedSyntax
  let cols ← (xs.zip τs).mapM fun (x, τ) =>
    return (nameOf x, ← instantiateMVars (← elabTermEnsuringType τ (mkSort 1)))
  let s ← exprToSyntax (← mkSchema cols)
  let rows ← rows.mapM fun r => do
    let cells : Array Term := r.getElems.map (⟨·⟩)
    unless cells.size == cols.size do
      throwErrorAt (mkNullNode cells) "tribble: row has {cells.size} cells, expected {cols.size}"
    cells.foldrM (init := ← `(())) fun c acc => `(($c, $acc))
  elabClosed (← `((⟨[$rows,*]⟩ : DataFrame $s)))

end Tidy
