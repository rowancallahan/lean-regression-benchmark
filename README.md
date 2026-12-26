# lean-regression-benchmark

Typed data frames in Lean 4 with dplyr syntax. Pure functions, no file IO, no Mathlib.

```bash
lake build
```

Then open `Examples.lean` in VS Code and put the cursor on an `#eval`.

## Files

| File | Contents |
|---|---|
| `Tidy/Core.lean` | The data frame type and the verbs, as ordinary functions |
| `Tidy/Theorems.lean` | What is proved about the verbs |
| `Tidy/DSL.lean` | The `\|>` verb syntax (metaprogramming; only translates to `Core`) |
| `Examples.lean` | Every verb in use, with checks that run at build time |

## Semantics

A schema is a list of column names and types, and it is part of the data frame's type:
`DataFrame [("id", Nat), ("height", Rat)]`. A row is a nested tuple. A frame is a list of rows.

| Syntax | Meaning |
|---|---|
| `filter(p, q)` | keep rows where `p && q` |
| `select(a, b)`, `select(-c(a))` | keep or drop columns |
| `mutate(z = e)` | add `z`, or overwrite it in place; later bindings see earlier ones |
| `rename(new = old)` | rename a column |
| `arrange(a, desc(b))` | stable sort |
| `pull(a)` | the column as a `List` |
| `group_by(g) \|> summarise(m = mean x, k = n())` | one row per group |
| `pivot_longer(c(a, b), names_to = "k", values_to = "v")` | stack same-typed columns |
| `pivot_wider(names_from = k, values_from = v, names = c(a, b))` | `Except String (DataFrame _)` |

Chain verbs with `|>` or `%>%`; they mean the same. `|>` still pipes into ordinary functions.

Functions are applied Lean-style inside a verb: `mean x`, not `mean(x)`.

## Differences from dplyr

- `pivot_wider` needs `names`, because the new columns are part of the type.
  Missing, duplicated or unexpected cells are errors; there is no `NA` fill.
- Groups come out in order of first appearance, not sorted.
- `summarise` needs a `group_by`, and `group_by` only supports `summarise`.
- `mean` works on `Rat` and `Float` only, since `Nat` division truncates.
- `arrange` does not accept `Float` keys: NaN means there is no lawful order.
- `group_by` and `pivot_wider` take quadratic time.
- No joins.
