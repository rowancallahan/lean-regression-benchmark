import Tidy
/-! Put the cursor on an `#eval` to see the output. The `#guard`s run at build time. -/
open Tidy

def plants := tribble {
  id : Nat, species : String, height : Rat, weight : Rat;
  1, "fern", 10, 2;
  2, "moss", 1, 1/2;
  3, "fern", 14, 3;
  4, "moss", 2, 1 }

#eval plants
#eval plants |> filter(species == "fern", height > 11)
#eval plants |> select(id, height) |> arrange(desc(height))
#eval plants |> select(-c(weight)) |> rename(cm = height)
#eval plants |> mutate(ratio = height / weight, double = ratio * 2, id = s!"p{id}")
#eval plants
  |> group_by(species)
  |> summarise(count = n(), avg = mean height, total = sum weight)
  |> arrange(avg)

/-! ## Pivots -/

def long := plants |> pivot_longer(c(height, weight), names_to = "metric", values_to = "value")
#eval long

/-- `pivot_wider` can fail, so the result is in `Except String`. Later verbs carry on inside it. -/
def wide := long |> pivot_wider(names_from = metric, values_from = value, names = c(height, weight))
#eval wide
#eval wide |> filter(height > 5) |> select(id, weight)

/-! ## Checks -/

-- `%>%` means the same, and `|>` still pipes into ordinary functions.
#guard (plants %>% filter(height > 5) %>% pull(id)) == (plants |> filter(height > 5) |> pull(id))
#guard (plants |> pull(id) |> List.length) == 4

#guard (plants |> filter(height > 5) |> pull(id)) == [1, 3]
#guard (plants |> arrange(species, desc(height)) |> pull(id)) == [3, 1, 4, 2]
#guard (plants |> group_by(species) |> summarise(m = mean height) |> pull(m)) == [12, 3/2]
#guard (plants |> group_by(species) |> summarise(k = n()) |> pull(k)) == [2, 2]
#guard (plants |> mutate(height = height * 2) |> pull(height)) == [20, 2, 28, 4]
#guard (plants |> rename(cm = height)).nrow == 4
#guard long.nrow == 8

/-- A missing cell is an error. -/
example : (match long |> filter(value > 1/2)
    |> pivot_wider(names_from = metric, values_from = value, names = c(height, weight)) with
  | .error e => e | .ok _ => "ok") = "no value for column 'weight'" := by native_decide

/-- error: tidy: no column 'heigth'. Columns: [id, species, height, weight] -/
#guard_msgs in #check plants |> select(heigth)

/-! ## Proofs about pipelines. The DSL unfolds to `Tidy.Core`, so `Tidy.Theorems` applies. -/

example (cutoff : Rat) (r) (h : r ∈ (plants |> filter(height > cutoff)).rows) :
    Row.get "height" r > cutoff := by
  simpa using ((mem_filter _ _ _).1 h).2

/-- Pivoting longer and back returns the original data. -/
example : wide = .ok plants :=
  pivotWider_pivotLonger (σ := Rat) plants [("id", Nat), ("species", String)] ["height", "weight"]
    "metric" "value" (by decide) (by decide) (by decide)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
