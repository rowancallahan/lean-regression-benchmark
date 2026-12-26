import Tidy.Core
/-! # What is proved about the verbs -/
namespace Tidy
variable {s : Schema}

/-! ## Columns -/

/-- The position of a column appended by `mutate`. -/
@[instance_reducible] def Col.last (n : String) (τ : Type) : (s : Schema) → Col (s ++ [(n, τ)]) n τ
  | [] => .here
  | _ :: s => .there (Col.last n τ s)

/-- An old column's position after appending columns. -/
@[instance_reducible] def Col.weaken {n τ} (t : Schema) : {s : Schema} → Col s n τ → Col (s ++ t) n τ
  | _, .here => .here
  | _, .there c => .there (c.weaken t)

theorem get_last {n τ} (v : τ) : {s : Schema} → (r : Row s) →
    (Col.last n τ s).get (Row.append r (v, ())) = v
  | [], _ => rfl
  | _ :: _, r => get_last v r.2

theorem get_weaken {t n τ} (r' : Row t) : {s : Schema} → (c : Col s n τ) → (r : Row s) →
    (c.weaken t).get (Row.append r r') = c.get r
  | _, .here, _ => rfl
  | _, .there c, r => get_weaken r' c r.2

/-- `mutate` puts `f` in the new column... -/
theorem mutate_new {n τ} (df : DataFrame s) (f : Row s → τ) :
    (df.mutate n f).rows.map (Col.last n τ s).get = df.rows.map f := by
  simp only [DataFrame.mutate, List.map_map]
  exact List.map_congr_left fun r _ => get_last (f r) r

/-- ...and leaves every old column alone. -/
theorem mutate_old {n m τ σ} (df : DataFrame s) (f : Row s → τ) (c : Col s m σ) :
    (df.mutate n f).rows.map (c.weaken [(n, τ)]).get = df.rows.map c.get := by
  simp only [DataFrame.mutate, List.map_map]
  exact List.map_congr_left fun r _ => get_weaken _ c r

/-! ## filter, select, arrange -/

theorem mem_filter (df : DataFrame s) (p : Row s → Bool) (r : Row s) :
    r ∈ (df.filter p).rows ↔ r ∈ df.rows ∧ p r := List.mem_filter

theorem filter_filter (df : DataFrame s) (p q : Row s → Bool) :
    (df.filter p).filter q = df.filter fun r => p r && q r := by
  simp [DataFrame.filter, List.filter_filter, Bool.and_comm]

/-- `filter p` and `filter (not p)` split the rows: nothing lost, nothing duplicated. -/
theorem filter_split (df : DataFrame s) (p : Row s → Bool) :
    ((df.filter p).rows ++ (df.filter fun r => !p r).rows).Perm df.rows :=
  List.filter_append_perm p df.rows

theorem nrow_select (df : DataFrame s) (t : Schema) [Select s t] :
    (df.select t).nrow = df.nrow := by simp [DataFrame.select, DataFrame.nrow]

theorem nrow_mutate {τ} (df : DataFrame s) (n : String) (f : Row s → τ) :
    (df.mutate n f).nrow = df.nrow := by simp [DataFrame.mutate, DataFrame.nrow]

theorem arrange_perm (df : DataFrame s) (cmp : Row s → Row s → Ordering) :
    (df.arrange cmp).rows.Perm df.rows := List.mergeSort_perm _ _

/-- Sorted, provided `cmp` is a lawful order. (`Float` is not one, because of NaN.) -/
theorem arrange_sorted (df : DataFrame s) (cmp : Row s → Row s → Ordering) [Std.TransCmp cmp] :
    (df.arrange cmp).rows.Pairwise fun a b => (cmp a b).isLE := by
  apply List.pairwise_mergeSort
  · intro a b c; exact Std.TransCmp.isLE_trans
  · intro a b
    rw [Std.OrientedCmp.eq_swap (cmp := cmp) (a := b)]
    cases cmp a b <;> simp

instance : Std.TransOrd Rat :=
  Std.TransOrd.compareOfLessAndEq_of_antisymm_of_trans_of_total_of_not_le
    Rat.le_antisymm Rat.le_trans (fun _ _ => Rat.le_total) Rat.not_le

/-! ## group_by -/

private theorem partition_perm {α κ} [DecidableEq κ] (f : α → κ) (xs : List α) (ks : List κ)
    (nodup : ks.Nodup) (cover : ∀ x ∈ xs, f x ∈ ks) :
    (ks.flatMap fun k => xs.filter fun x => f x == k).Perm xs := by
  induction ks generalizing xs with
  | nil => cases xs with
    | nil => simp
    | cons x _ => exact absurd (cover x (by simp)) (by simp)
  | cons k ks ih =>
    have ⟨hk, hks⟩ := List.nodup_cons.1 nodup
    have rest := ih (xs.filter fun x => !(f x == k)) hks (by
      intro x hx
      have ⟨hx, hne⟩ := List.mem_filter.1 hx
      have := cover x hx
      simp_all)
    have same : (ks.flatMap fun j => (xs.filter fun x => !(f x == k)).filter fun x => f x == j)
        = ks.flatMap fun j => xs.filter fun x => f x == j := by
      simp only [List.flatMap_def]
      congr 1
      apply List.map_congr_left
      intro j hj
      rw [List.filter_filter]
      apply List.filter_congr
      intro x _
      by_cases h : f x = j
      · have : j ≠ k := fun e => hk (e ▸ hj)
        simp [h, this]
      · simp [h]
    rw [same] at rest
    exact (List.Perm.append_left _ rest).trans (List.filter_append_perm _ xs)

private theorem nodup_eraseDups {κ} [DecidableEq κ] (xs : List κ) : xs.eraseDups.Nodup := by
  match xs with
  | [] => simp
  | x :: xs =>
    rw [List.eraseDups_cons, List.nodup_cons]
    exact ⟨by simp [List.mem_eraseDups], nodup_eraseDups _⟩
termination_by xs.length
decreasing_by simpa using Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- The groups partition the rows. -/
theorem groupBy_perm (df : DataFrame s) (k : Schema) [Select s k] [DecidableEq (Row k)] :
    ((df.groupBy k).groups.flatMap (·.rows)).Perm df.rows := by
  have := partition_perm (Select.proj : Row s → Row k) df.rows
    (df.rows.map Select.proj).eraseDups (nodup_eraseDups _)
    (fun x hx => List.mem_eraseDups.2 (List.mem_map_of_mem hx))
  simpa [DataFrame.groupBy, List.flatMap_def, List.map_attach_eq_pmap, List.map_pmap] using this

/-- No key appears twice. -/
theorem groupBy_nodup (df : DataFrame s) (k : Schema) [Select s k] [DecidableEq (Row k)] :
    ((df.groupBy k).groups.map (·.key)).Nodup := by
  simpa [DataFrame.groupBy, List.map_attach_eq_pmap, List.map_pmap] using
    nodup_eraseDups (df.rows.map (Select.proj : Row s → Row k))

/-! ## Pivots -/

theorem cells_names {σ} : (ns : List String) → (r : Row (uniform σ ns)) →
    (Row.cells ns r).map (·.1) = ns
  | [], _ => rfl
  | n :: ns, r => by simp [Row.cells, cells_names ns r.2]

theorem nrow_pivotLonger (df : DataFrame s) (k : Schema) (σ : Type) (ns : List String)
    (a b : String) [Select s k] [Select s (uniform σ ns)] :
    (df.pivotLonger k σ ns a b).nrow = df.nrow * ns.length := by
  have len (r : Row (uniform σ ns)) : (Row.cells ns r).length = ns.length := by
    simpa using congrArg List.length (cells_names ns r)
  simp only [DataFrame.pivotLonger, DataFrame.nrow]
  induction df.rows with
  | nil => simp
  | cons r rs ih => simp [ih, len, Nat.add_mul, Nat.add_comm]

private theorem ofCells_congr {σ} {xs ys : List (String × σ)} : (ns : List String) →
    (∀ n ∈ ns, xs.filter (·.1 == n) = ys.filter (·.1 == n)) →
    Row.ofCells xs ns = Row.ofCells ys ns
  | [], _ => rfl
  | n :: ns, h => by
    simp only [Row.ofCells]
    rw [h n (by simp), ofCells_congr ns fun m hm => h m (by simp [hm])]

theorem ofCells_cells {σ} : (ns : List String) → ns.Nodup → (r : Row (uniform σ ns)) →
    Row.ofCells (Row.cells ns r) ns = .ok r
  | [], _, _ => rfl
  | n :: ns, nodup, r => by
    have ⟨hn, hns⟩ := List.nodup_cons.1 nodup
    have none_left : (Row.cells ns r.2).filter (·.1 == n) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx e
      have : x.1 ∈ (Row.cells ns r.2).map (·.1) := List.mem_map_of_mem hx
      rw [cells_names] at this
      exact hn (by simpa using (beq_iff_eq.1 e) ▸ this)
    have tail : Row.ofCells ((n, r.1) :: Row.cells ns r.2) ns = .ok r.2 := by
      rw [ofCells_congr (ys := Row.cells ns r.2) ns, ofCells_cells ns hns r.2]
      intro m hm
      have : n ≠ m := fun e => hn (e ▸ hm)
      simp [this]
    simp [Row.cells, Row.ofCells, none_left, tail, Except.map]

/-- What `pivotLonger` does, on (key, row) pairs. -/
private def gather {κ σ} (ns : List String) (rows : List (κ × Row (uniform σ ns))) :
    List (κ × String × σ) :=
  rows.flatMap fun x => (Row.cells ns x.2).map fun c => (x.1, c)

private theorem eraseDups_gather {κ σ} [DecidableEq κ] (ns : List String) (ne : ns ≠ []) :
    (rows : List (κ × Row (uniform σ ns))) → (rows.map (·.1)).Nodup →
    ((gather ns rows).map (·.1)).eraseDups = rows.map (·.1)
  | [], _ => rfl
  | x :: rows, nodup => by
    have ⟨hx, hrows⟩ := List.nodup_cons.1 nodup
    have ih := eraseDups_gather ns ne rows hrows
    have step : ((gather ns rows).map (·.1)).filter (fun k => !(k == x.1))
        = (gather ns rows).map (·.1) := by
      rw [List.filter_eq_self]
      intro k hk
      have : k ∈ rows.map (·.1) := by rw [← ih]; exact List.mem_eraseDups.2 hk
      have : k ≠ x.1 := fun e => hx (by simpa only [← e] using this)
      simp [this]
    cases ns with
    | nil => exact absurd rfl ne
    | cons n ns =>
      have split : (gather (n :: ns) (x :: rows)).map (·.1)
          = x.1 :: ((Row.cells ns x.2.2).map (fun _ => x.1) ++ (gather (n :: ns) rows).map (·.1)) := by
        simp [gather, Row.cells, Function.comp_def]
      rw [split, List.eraseDups_cons, List.filter_append, step]
      have : ((Row.cells ns x.2.2).map (fun _ => x.1)).filter (fun k => !(k == x.1)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro k hk
        obtain ⟨_, _, rfl⟩ := List.mem_map.1 hk
        simp
      rw [this, List.nil_append, ih, List.map_cons]

private theorem filter_gather {κ σ} [DecidableEq κ] (ns : List String) :
    (rows : List (κ × Row (uniform σ ns))) → (rows.map (·.1)).Nodup → ∀ x ∈ rows,
    ((gather ns rows).filter (·.1 == x.1)).map (·.2) = Row.cells ns x.2
  | [], _, _, hx => by simp at hx
  | y :: rows, nodup, x, hx => by
    have ⟨hy, hrows⟩ := List.nodup_cons.1 nodup
    have split : gather ns (y :: rows) = (Row.cells ns y.2).map (fun c => (y.1, c)) ++ gather ns rows := by
      simp [gather]
    rw [split, List.filter_append, List.map_append]
    rcases List.mem_cons.1 hx with rfl | hx
    · have : (gather ns rows).filter (·.1 == x.1) = [] := by
        rw [List.filter_eq_nil_iff]
        intro z hz e
        obtain ⟨w, hw, hz⟩ := List.mem_flatMap.1 hz
        obtain ⟨c, _, rfl⟩ := List.mem_map.1 hz
        have e : w.1 = x.1 := beq_iff_eq.1 e
        exact hy (show x.1 ∈ _ by rw [← e]; exact List.mem_map_of_mem (f := (·.1)) hw)
      rw [this]
      simp [List.filter_map, Function.comp_def]
    · have : y.1 ≠ x.1 := fun e => hy (show y.1 ∈ _ by rw [e]; exact List.mem_map_of_mem (f := (·.1)) hx)
      rw [filter_gather ns rows hrows x hx]
      simp [List.filter_map, Function.comp_def, this]

private theorem mapM_ok {κ β} (f : κ → Except String (κ × β)) : (rows : List (κ × β)) →
    (∀ x ∈ rows, f x.1 = .ok x) → (rows.map (·.1)).mapM f = .ok rows
  | [], _ => rfl
  | x :: rows, h => by
    rw [List.map_cons, List.mapM_cons, h x (by simp), mapM_ok f rows fun y hy => h y (by simp [hy])]
    rfl

private theorem widen_gather {κ σ} [DecidableEq κ] (ns : List String) (ne : ns ≠ [])
    (hns : ns.Nodup) (rows : List (κ × Row (uniform σ ns))) (hrows : (rows.map (·.1)).Nodup) :
    widen ns (gather ns rows) = .ok rows := by
  have expected : (gather ns rows).find? (fun x => !ns.contains x.2.1) = none := by
    rw [List.find?_eq_none]
    intro z hz
    obtain ⟨w, _, hz⟩ := List.mem_flatMap.1 hz
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hz
    have : c.1 ∈ (Row.cells ns w.2).map (·.1) := List.mem_map_of_mem hc
    rw [cells_names] at this
    simp [this]
  simp only [widen, expected]
  rw [eraseDups_gather ns ne rows hrows]
  apply mapM_ok
  intro x hx
  rw [filter_gather ns rows hrows x hx, ofCells_cells ns hns]
  rfl

/-- `pivotWider` undoes `pivotLonger` when the kept columns identify each row.
The last three hypotheses say that instance search picked the intended columns; for a concrete
schema each is `fun _ _ _ => rfl`. -/
theorem pivotWider_pivotLonger {σ} (df : DataFrame s) (k : Schema) (ns : List String) (a b : String)
    [Select s k] [Select s (uniform σ ns)] [DecidableEq (Row k)]
    [Select (k ++ [(a, String), (b, σ)]) k]
    [Col (k ++ [(a, String), (b, σ)]) a String] [Col (k ++ [(a, String), (b, σ)]) b σ]
    (ne : ns ≠ []) (hns : ns.Nodup)
    (keys : (df.rows.map (Select.proj : Row s → Row k)).Nodup)
    (hk : ∀ (r : Row k) (n : String) (v : σ),
      (Select.proj (Row.append r (n, v, ()) : Row (k ++ [(a, String), (b, σ)])) : Row k) = r)
    (ha : ∀ (r : Row k) (n : String) (v : σ),
      Row.get (s := k ++ [(a, String), (b, σ)]) a (Row.append r (n, v, ())) = n)
    (hb : ∀ (r : Row k) (n : String) (v : σ),
      Row.get (s := k ++ [(a, String), (b, σ)]) b (Row.append r (n, v, ())) = v) :
    (df.pivotLonger k σ ns a b).pivotWider k a b ns =
      .ok ⟨df.rows.map fun r =>
        Row.append (Select.proj r : Row k) (Select.proj r : Row (uniform σ ns))⟩ := by
  have := widen_gather ns ne hns
    (df.rows.map fun r => ((Select.proj r : Row k), (Select.proj r : Row (uniform σ ns))))
    (by simpa [Function.comp_def] using keys)
  have cells : (df.pivotLonger k σ ns a b).rows.map (fun r =>
      ((Select.proj r : Row k), Row.get a r, Row.get b r)) = gather ns
      (df.rows.map fun r => ((Select.proj r : Row k), (Select.proj r : Row (uniform σ ns)))) := by
    simp only [DataFrame.pivotLonger, gather, List.map_flatMap, List.flatMap_map, List.map_map]
    congr 1
    funext r
    apply List.map_congr_left
    intro c _
    simp only [Function.comp]
    rw [hk, ha, hb]
  unfold DataFrame.pivotWider
  rw [cells, this]
  simp [Except.map, Function.comp_def]

end Tidy
