# A tangent three-space next to a singular three-space

[Lean source](../OctonionRank/LowerBound/SingularThreeTangentSelection.lean)

`tangent_selection_from_singular_three` holds over `[Field F] [CharP F 2]`. It takes:
- a family `a : Fin 18 → Vec 8 F` of covectors that separates points, so that every nonzero `x` has some `i` with `a_i·x ≠ 0`;
- a totally singular three-dimensional subspace `D`.

It produces:
- two distinct labels `i` and `j`, both active somewhere on `D`;
- a nonzero `x ∈ D`;
- two vectors `y` and `z`, polar-orthogonal to all of `D`, with `B(y,z) = 1`;
- such that `x`, `y`, and `z` are all killed by `a_i` and `a_j`.

In [FourActiveExclusion.md](FourActiveExclusion.md), `D` is spanned by the polar normals of three labels. Then `span{x, y, z}` is a tangent three-space with null radical `x` inside the annihilator of those three labels together with `i` and `j`.

## Proof

1. **The labels and `x`.**
   - Separation gives `u ∈ D` and a label `i` with `a_i·u ≠ 0`.
   - It then gives `v ∈ D ∩ ker a_i` and a label `j` with `a_j·v ≠ 0`, so `i ≠ j`.
   - `x` spans the line `D ∩ ker a_i ∩ ker a_j`.
2. **A regular four-space.** Let `n_i` and `n_j` be the polar normals of `a_i` and `a_j`. After scaling, the pairs `(u, n_i)` and `(v, n_j')` are hyperbolic, where `n_j'` is the projection of `n_j` orthogonal to the first pair.
   - Their common orthogonal complement is a regular four-space (`zorn_pair_orthogonal_top_regular`).
   - It contains `x`, since `D` is totally singular and `x` is killed by `a_i` and `a_j`.
3. **The tangent directions.** `tangent_directions_of_regular_four` gives `y` and `z` in that four-space, orthogonal to `x`, with `B(y,z) = 1`.
   - `y` and `z` are orthogonal to `u`, `v`, and `x`, hence to `D`.
   - They are orthogonal to `n_i` and `n_j`, hence killed by `a_i` and `a_j`.

[Written proof](../../proofs/no_ten_flat_mixed_covectors.pdf)
