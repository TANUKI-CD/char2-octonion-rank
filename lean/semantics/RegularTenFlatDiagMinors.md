# Cube-face minors of a diagonal block (unused route)

Module: [RegularTenFlatDiagMinors.lean](../OctonionRank/LowerBound/RegularTenFlatDiagMinors.lean).
It holds over `[Field F] [CharP F 2] [IsAlgClosed F]`.

**Status.** This module and the interface `RegularTenFlatTwoQuadrics` (see
[RegularTenFlatTwoQuadrics.md](RegularTenFlatTwoQuadrics.md)) belong to the abandoned
"two quadrics" route. That route was meant to exclude the case `I₂ = 1` ("case Sq") of the
common-factor branch through the diagonal-block obstruction. Case Sq was later closed without the
diagonal blocks, in the CuspQuartic work. So the final theorem `zorn_no_regular_ten_flat`
(`Results/ExactRank.lean`) does not use this module.

The file is still in the import closure of `ExactRank`, through `TwoQuadricsSupport`,
`TwoQuadricsForms`, `TwoQuadricsFrobenius`, `TwoQuadricsCoincident`, and `CoincidentReducePoly`.
But no declaration of `RegularTenFlatDiagMinors` or `RegularTenFlatTwoQuadrics` is referenced
outside `TwoQuadricsSupport` and `TwoQuadricsForms`. Nothing downstream uses the
`twoQuadrics_*` lemmas of those two files.

## Statements

`P : RegularPairedData F` is the paired data and `D : RegularDiagonalFrames P` its local frames
(see [RegularTenFlatBlocks.md](RegularTenFlatBlocks.md)). Recall:
* `D.p₁ i` and `D.q₁ j` are the output and second coefficients of the first-local labels, on
  coordinates `0..3`, and they are dual up to nonzero diagonal scalars.
* `D.diag₁` states `∑_t α_t(v) (x_t·p₁ᵢ)(y'_t·q₁ⱼ) = 0` for `i ≠ j` and every `v`.

`P.w t` is the common quadratic column of label `t`, and `P.r t = √(P.w t)` (see
[RegularTenFlatIncidence.md](RegularTenFlatIncidence.md)).

* `diag_entry_forms`: there are covectors `ℓ i j` such that for all `i ≠ j` and every label `t`,
  `(x_t · p₁ᵢ)(y'_t · q₁ⱼ) = (ℓᵢⱼ · r_t)²`. The label function on the left is
  relation-orthogonal by `diag₁`, so `exists_w_coeff` writes it as `c · w_t`. Then take
  `ℓᵢⱼ = √c`, using `dot_vecSqrt_sq`. The values of `ℓ i i` are irrelevant (they are set to 0).
* `diag_face_minor`: for `i ≠ j`, `k ≠ l`, `i ≠ l`, `k ≠ j`, and every `t`,
  `(ℓᵢⱼ·r_t)(ℓₖₗ·r_t) = (ℓᵢₗ·r_t)(ℓₖⱼ·r_t)`. Both sides square to
  `(x_t·p₁ᵢ)(x_t·p₁ₖ)(y'_t·q₁ⱼ)(y'_t·q₁ₗ)`, and squaring is injective in characteristic two.
