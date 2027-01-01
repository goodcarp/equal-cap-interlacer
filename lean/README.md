# What Lean checks

Lean and Mathlib 4.33.1, pinned by `lean-toolchain` and `lake-manifest.json`. No `sorry`, no added axiom, no `native_decide`. The theorems depend on `propext`, `Classical.choice` and `Quot.sound` only; `Axioms.lean` prints this.

```sh
lake exe cache get        # compiled Mathlib
lake build
lake env lean Axioms.lean
```

| Theorem | Statement |
|---|---|
| `H_series` | `H n r k` is the Ehrhart numerator: `(1 - X)^n` times the series of the lattice point counts |
| `H_shape` | for `n ≤ k ≤ rn - n` it has degree `n - 1`, value 1 at 0, and the number of interior lattice points as leading coefficient, which is positive |
| `grid_lt` | the points `x_{n,j}` increase with `j` |
| `zeros_of_signs` | if the signs of Theorem 1 hold for a slice, it has exactly `n - 1` zeros, one in each gap, all simple and negative |
| `zeros_of_signs_combination` | the same for nonzero combinations with nonnegative coefficients |
| `oneZeroPerGap_three` | the conclusion for `n = 3`, every cap and every level, with no hypothesis left |

**Not checked in Lean:** the signs themselves for `n ≥ 4`. They are the hypothesis `SignTheorem n r k`. The paper proves them by the certificates for `n ≤ 100` and by the written proof for `n ≥ 101`.

`Criterion.lean`, `Reciprocity.lean` and most of `Counting.lean` come from [hypersimplex-real-rootedness](https://github.com/goodcarp/hypersimplex-real-rootedness).
