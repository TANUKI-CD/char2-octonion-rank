# Change of basis on one side

Module: [RegularTenFlatCongruence.lean](../OctonionRank/LowerBound/RegularTenFlatCongruence.lean).
Part A of the regular ten-label flat. The group note is
[RegularTenFlatIndependent.md](RegularTenFlatIndependent.md).

## Content

* `isAlt_congr`: in characteristic two, `Z M Zᵀ` is alternating when `M` is.
* `dyadMatrix_congr`: `dyadMatrix (Z x) (Z y) = Z (x yᵀ) Zᵀ`.
* `polarPart_congr`: `polarPart (Z M Zᵀ) = Z (polarPart M) Zᵀ`.
* `RegularSide.A_eq_sum`: `A v = ∑_t α_t(v) • dyad_t`, the matrix form of the field `sum`.
* `RegularSide.congr s Z hZ` is the side transported by an invertible `Z`. It has the same
  `α`, the factors `Z x_t` and `Z y_t`, and the block `Z (A v) Zᵀ`. The field `onto` is proved
  with `Z⁻¹`, and `six` is unchanged because `α` is unchanged.
* `congr_dyad`: the new dyads are `Z dyad_t Zᵀ`.
* `congr_linearIndependent`: independence of the new dyads implies independence of the old.
  Congruence is a linear map on matrices.
* `congr_x_ne_zero`, `congr_y_ne_zero`: nonzero factors stay nonzero.
* `exists_matrix_to_standard`: an invertible `Z` sends a given basis `v₀..v₃` of `F⁴` to the
  standard basis `Pi.single i 1`.

## Meaning

The same congruence acts on both factors, which is a coordinate change on the
four-dimensional factor space of one block. Each side is a separate abstract structure, so one
can change coordinates on the plus side without touching the minus side. The paired data
(`RegularPairedData`) is not transported. Only the single `RegularSide` is.

Callers use it to reach normal forms. `RegularTenFlatIndependent` and
`RegularTenFlatPolarClass` send two complementary factor planes to the coordinate planes
(`x_a = e₀`, `y_a = e₁`, `x_b = e₂`, `y_b = e₃`). They also send a common vector of all nonsquare
planes to `e₀`. The
companion invariance lemmas for polar spans and square labels (`congrLin`,
`congr_linearIndependent_of`) are in `RegularTenFlatPolarClass`.

[Written proof](../../proofs/maximal_flat_polar_obstructions.pdf)
