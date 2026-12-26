/-!
# Core: typed data frames and pure verbs

No syntax tricks here. `Tidy.DSL` only translates dplyr-looking text into calls to
these functions, and `Tidy.Theorems` proves things about these functions.
-/
namespace Tidy

/-! ## Schemas and rows -/

/-- Column names with their types. This lives in the *type* of a data frame. -/
abbrev Schema := List (String × Type)

/-- A row is a nested tuple: `Row [("id", Nat), ("y", Rat)]` is `Nat × Rat × Unit`. -/
@[reducible] def Row : Schema → Type
  | [] => Unit
  | (_, τ) :: s => τ × Row s

structure DataFrame (s : Schema) where
  rows : List (Row s)

/-- `Col s n τ` is a position in `s` holding a column named `n` of type `τ`.
Lean finds it by instance search, so a misspelled column does not compile. -/
class inductive Col : Schema → String → outParam Type → Type 1
  | here {n τ s} : Col ((n, τ) :: s) n τ
  | there {c s n τ} : Col s n τ → Col (c :: s) n τ

instance (priority := high) {n τ s} : Col ((n, τ) :: s) n τ := .here
instance {c s n τ} [h : Col s n τ] : Col (c :: s) n τ := .there h

-- Look through `++`, so results of `mutate` and the pivots can be used without the DSL.
instance {t n τ} [h : Col t n τ] : Col ([] ++ t) n τ := h
instance {c s t n τ} [h : Col (c :: (s ++ t)) n τ] : Col ((c :: s) ++ t) n τ := h

def Col.get {s n τ} : Col s n τ → Row s → τ
  | .here, r => r.1
  | .there c, r => c.get r.2

/-- Value of column `n` in a row. -/
def Row.get {s τ} (n : String) [c : Col s n τ] (r : Row s) : τ := c.get r

def Row.append : {s t : Schema} → Row s → Row t → Row (s ++ t)
  | [], _, _, r' => r'
  | _ :: _, _, r, r' => (r.1, Row.append r.2 r')

/-- The schema after overwriting one column with a new name and type. -/
def Col.replaced {s n τ} (m : String) (σ : Type) : Col s n τ → Schema
  | .here (s := s) => (m, σ) :: s
  | .there (c := x) c => x :: c.replaced m σ

def Col.replace {s n τ σ} (m : String) (v : σ) : (c : Col s n τ) → Row s → Row (c.replaced m σ)
  | .here, r => (v, r.2)
  | .there c, r => (r.1, c.replace m v r.2)

/-- `Select s t`: every column of `t` is available in `s`. -/
class Select (s t : Schema) where
  proj : Row s → Row t

instance {s} : Select s [] := ⟨fun _ => ()⟩
instance {s n τ t} [Col s n τ] [Select s t] : Select s ((n, τ) :: t) :=
  ⟨fun r => (Row.get n r, Select.proj r)⟩

/-! ## dplyr verbs -/

namespace DataFrame
variable {s : Schema}

def nrow (df : DataFrame s) : Nat := df.rows.length

def pull {τ} (df : DataFrame s) (n : String) [Col s n τ] : List τ := df.rows.map (Row.get n)

def filter (df : DataFrame s) (p : Row s → Bool) : DataFrame s := ⟨df.rows.filter p⟩

def select (df : DataFrame s) (t : Schema) [Select s t] : DataFrame t := ⟨df.rows.map Select.proj⟩

/-- Append a new column. -/
def mutate {τ} (df : DataFrame s) (n : String) (f : Row s → τ) : DataFrame (s ++ [(n, τ)]) :=
  ⟨df.rows.map fun r => Row.append r (f r, ())⟩

/-- Overwrite column `n` in place, calling the result `m`. -/
def replace {τ σ} (df : DataFrame s) (n m : String) [c : Col s n τ] (f : Row s → σ) :
    DataFrame (c.replaced m σ) :=
  ⟨df.rows.map fun r => c.replace m (f r) r⟩

instance : Ord Rat := ⟨fun a b => compareOfLessAndEq a b⟩

/-- Stable sort. -/
def arrange (df : DataFrame s) (cmp : Row s → Row s → Ordering) : DataFrame s :=
  ⟨df.rows.mergeSort fun a b => (cmp a b).isLE⟩

end DataFrame

/-! ## group_by / summarise -/

/-- One column of one group. It carries a proof that it is not empty, so `mean` never divides by 0. -/
structure Column (α : Type) where
  toList : List α
  nonempty : toList ≠ []

structure Group (k s : Schema) where
  key : Row k
  rows : List (Row s)
  nonempty : rows ≠ []

structure Grouped (k s : Schema) where
  groups : List (Group k s)

def Group.col {k s τ} (g : Group k s) (n : String) [Col s n τ] : Column τ :=
  ⟨g.rows.map (Row.get n), by simpa using g.nonempty⟩

/-- Groups appear in order of first occurrence (dplyr sorts them by key). Quadratic time. -/
def DataFrame.groupBy {s} (df : DataFrame s) (k : Schema) [Select s k] [DecidableEq (Row k)] :
    Grouped k s :=
  let key : Row s → Row k := Select.proj
  ⟨(df.rows.map key).eraseDups.attach.map fun ⟨i, hi⟩ =>
    { key := i
      rows := df.rows.filter fun r => key r == i
      nonempty := by
        obtain ⟨r, hr, rfl⟩ := List.mem_map.1 (List.mem_eraseDups.1 hi)
        exact List.ne_nil_of_mem (List.mem_filter.2 ⟨hr, by simp⟩) }⟩

def Grouped.summarise {k s t} (g : Grouped k s) (f : Group k s → Row t) : DataFrame (k ++ t) :=
  ⟨g.groups.map fun i => Row.append i.key (f i)⟩

/-- Types with real division. `Nat` and `Int` are left out: their `/` silently truncates. -/
class Fractional (α : Type) where
  div : α → α → α
  ofNat : Nat → α
instance : Fractional Rat := ⟨(· / ·), fun n => n⟩
instance : Fractional Float := ⟨(· / ·), Float.ofNat⟩

def sum {α} [Add α] [Zero α] (x : Column α) : α := x.toList.sum
def mean {α} [Add α] [Zero α] [Fractional α] (x : Column α) : α :=
  Fractional.div (sum x) (Fractional.ofNat x.toList.length)

/-! ## Pivots -/

/-- Several columns sharing one type. -/
@[reducible] def uniform (σ : Type) : List String → Schema
  | [] => []
  | n :: ns => (n, σ) :: uniform σ ns

/-- Read a block of same-typed columns as (name, value) pairs. -/
def Row.cells {σ} : (ns : List String) → Row (uniform σ ns) → List (String × σ)
  | [], _ => []
  | n :: ns, r => (n, r.1) :: Row.cells ns r.2

/-- Inverse of `Row.cells`. Each name must occur exactly once. -/
def Row.ofCells {σ} (cells : List (String × σ)) :
    (ns : List String) → Except String (Row (uniform σ ns))
  | [] => .ok ()
  | n :: ns =>
    match cells.filter (·.1 == n) with
    | [(_, v)] => (Row.ofCells cells ns).map fun r => (v, r)
    | [] => .error s!"no value for column '{n}'"
    | vs => .error s!"{vs.length} values for column '{n}'"

/-- `k`: columns to keep. `ns`: columns to stack, all of type `σ`. -/
def DataFrame.pivotLonger {s} (df : DataFrame s) (k : Schema) (σ : Type) (ns : List String)
    (namesTo valuesTo : String) [Select s k] [Select s (uniform σ ns)] :
    DataFrame (k ++ [(namesTo, String), (valuesTo, σ)]) :=
  ⟨df.rows.flatMap fun r =>
    (Row.cells ns (Select.proj r)).map fun (n, v) => Row.append (Select.proj r : Row k) (n, v, ())⟩

/-- The algorithm behind `pivotWider`, on (key, name, value) triples. -/
def widen {κ σ} [DecidableEq κ] (ns : List String) (xs : List (κ × String × σ)) :
    Except String (List (κ × Row (uniform σ ns))) :=
  match xs.find? (fun x => !ns.contains x.2.1) with
  | some x => .error s!"unexpected name '{x.2.1}'; expected one of {ns}"
  | none =>
    (xs.map (·.1)).eraseDups.mapM fun i =>
      (Row.ofCells ((xs.filter (·.1 == i)).map (·.2)) ns).map fun r => (i, r)

/-- `ns` must be written out: the new columns are part of the result's type, so they cannot be
discovered from the data. Missing, duplicated or unexpected cells are an error, never a fill. -/
def DataFrame.pivotWider {s σ} (df : DataFrame s) (k : Schema) (namesFrom valuesFrom : String)
    (ns : List String) [Select s k] [DecidableEq (Row k)]
    [Col s namesFrom String] [Col s valuesFrom σ] :
    Except String (DataFrame (k ++ uniform σ ns)) :=
  (widen ns (df.rows.map fun r =>
      ((Select.proj r : Row k), Row.get namesFrom r, Row.get valuesFrom r))).map
    fun out => ⟨out.map fun x => Row.append x.1 x.2⟩

/-! ## Printing -/

class ShowSchema (s : Schema) where
  header : List String
  cells : Row s → List String
instance : ShowSchema [] := ⟨[], fun _ => []⟩
instance {n τ s} [ToString τ] [ShowSchema s] : ShowSchema ((n, τ) :: s) :=
  ⟨n :: ShowSchema.header s, fun r => toString r.1 :: ShowSchema.cells r.2⟩

def DataFrame.render {s} [ShowSchema s] (df : DataFrame s) : String :=
  let table := ShowSchema.header s :: df.rows.map ShowSchema.cells
  let widths := (List.range s.length).map fun i =>
    (table.map fun r => (r[i]?.getD "").length).foldl max 0
  let line r := " | ".intercalate ((r.zip widths).map fun (c, w) => c.pushn ' ' (w - c.length))
  let rule := "-+-".intercalate (widths.map fun w => "".pushn '-' w)
  "\n".intercalate (line (ShowSchema.header s) :: rule :: table.tail.map line)

instance {s} [ShowSchema s] : Repr (DataFrame s) := ⟨fun df _ => "\n" ++ df.render⟩
instance {s} [ShowSchema s] : ToString (DataFrame s) := ⟨DataFrame.render⟩

end Tidy
