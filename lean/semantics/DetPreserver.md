# Linear similitudes of the 2 × 2 determinant

`det_similitude_preserver` (module `OctonionRank.LowerBound.DetPreserver`) states: let `F` be any field, `W` an `F`-linear endomorphism of `Matrix (Fin 2) (Fin 2) F`, and `ρ ≠ 0` with `(W X).det = ρ * X.det` for every matrix `X`. Then there are matrices `A`, `B`, both `IsUnit` (invertible), such that either `W X = A * X * B` for all `X`, or `W X = A * Xᵀ * B` for all `X`. The disjunction sits outside the universal quantifier. One of the two formulas holds for every `X` at once, so `W` does not choose between them pointwise.

This is the classical description of the similitude group of the split quaternary quadratic form `(M₂, det)`. It is used in the smooth + smooth case of the ten-flat exclusion. The proof uses the normalization below. No field hypothesis is used: there is no `CharP` and no `IsAlgClosed`, so the result also holds in characteristic 2 and over finite fields. The hypothesis `hW` compares the values of the two quadratic forms at every point of `F⁴`. Over every field this is equivalent to equality of the forms, because a quadratic form is determined by its values at the basis vectors `eᵢ` and at the sums `eᵢ + eⱼ`. The proof uses only such evaluations.

## Proof

All matrix units are written as literals `!![1, 0; 0, 0]` and so on.

1. `detSandwich_of_mul`. If `X ↦ P * W X * Q` has the required form and `P`, `Q` are units, then `W` has it too, with `A` replaced by `P⁻¹A` and `B` by `BQ⁻¹`. The map `detSandwichMap P Q W` is `X ↦ P * W X * Q` as a linear map, and its multiplier is `det P * det Q * ρ` (`detSandwichMap_det`).
2. `W E₁₁ ≠ 0`, since otherwise `ρ = det W(E₁₁ + E₂₂) = det W(E₂₂) = 0`. Also `det W E₁₁ = 0`. `exists_units_rank_one` shows that a nonzero singular `2 × 2` matrix equals `P⁻¹ E₁₁ Q⁻¹` for units `P` and `Q`. It permutes a nonzero entry into the corner with the swap matrix and then applies explicit elementary matrices (`exists_units_corner`). So we may assume `W E₁₁ = E₁₁`.
3. `detSandwich_of_fix_corner`. With `N = W E₂₂`, `det(E₁₁ + N) = ρ` gives `N₂₂ = ρ ≠ 0`, and `det N = 0`. The explicit units `P = !![1, -N₁₂/ρ; 0, 1/ρ]` and `Q = !![1, 0; -N₂₁/ρ, 1]` fix `E₁₁` under `X ↦ PXQ` and send `N` to `E₂₂`. So we may also assume `W E₂₂ = E₂₂`.
4. `detSandwich_of_fix_diag`. Now `ρ = det W(1) = 1`. Let `N = W E₁₂` and `R = W E₂₁`. The equations `det(E₁₁ + N) = det(E₂₂ + N) = det N = 0` give `N₁₁ = N₂₂ = 0` and `N₁₂N₂₁ = 0`, and likewise for `R`. Then `det(N + R) = -1` gives `N₁₂R₂₁ + R₁₂N₂₁ = 1`. If `N₁₂ ≠ 0`, then `N₂₁ = R₁₂ = 0`, and `W X = diag(N₁₂, 1) X diag(R₂₁, 1)`. If `N₁₂ = 0`, then `R₁₂N₂₁ = 1` and `R₂₁ = 0`, and `W X = diag(R₁₂, 1) Xᵀ diag(N₂₁, 1)`. Linearity gives the formula for general `X` from `X = Σ Xᵢⱼ Eᵢⱼ` (`fin_two_decomp`).

The auxiliary definitions and lemmas are `private`. The only public declaration is `det_similitude_preserver`, and it is exactly the statement above, with no extra hypotheses. Axioms used: `propext`, `Classical.choice`, `Quot.sound`.

[Written proof](../../proofs/regular_pencil_paired_quadrics.pdf)
