# Complementary case with a square label: the affine chart

Module: [RegularTenFlatPolarSquareMain.lean](../OctonionRank/LowerBound/RegularTenFlatPolarSquareMain.lean).
This module supports `RegularSide.complementary_three_false`. See
[RegularTenFlatPolarSquareFinal.md](RegularTenFlatPolarSquareFinal.md). The module docstring
("The complementary case ... is impossible") describes the goal of the series. The contradiction
itself is in `RegularTenFlatPolarSquareFinal`.

## Setting

The setting is the canonical complementary normal form of
[RegularTenFlatComplementary.md](RegularTenFlatComplementary.md). There, `x_a = e₀`, `y_a = e₁`,
`x_b = e₂`, `y_b = e₃`, and the nonsquare factors lie in planes
`⟨(l,0,m r₁₂,m r₁₃),(0,l,m r₀₂,m r₀₃)⟩` with `δ = r₀₂r₁₃ + r₀₃r₁₂ ≠ 0`.

## Definitions

* `chartP₁ r₁₂ r₁₃ μ = (1, 0, μr₁₂, μr₁₃)` and `chartP₂ r₀₂ r₀₃ μ = (0, 1, μr₀₂, μr₀₃)`.
  These span the plane `S_μ` of the family with `l = 1`, `m = μ`. The plane at infinity `l = 0` is `span{e₂, e₃}`,
  the factor plane of `b`.

## Statements

* `mem_chart_of_sq`: suppose `ρ₂² = μ²(r₁₂²ρ₀² + r₀₂²ρ₁²)` and
  `ρ₃² = μ²(r₁₃²ρ₀² + r₀₃²ρ₁²)`. Then `ρ ∈ S_μ`. Taking square roots in characteristic two
  gives `ρ₂ = μ(r₁₂ρ₀ + r₀₂ρ₁)` and `ρ₃ = μ(r₁₃ρ₀ + r₀₃ρ₁)`, which is `ρ = ρ₀P₁ + ρ₁P₂`.
  The final module uses it to show that the two chart equations of the square factor have no
  common root.
* `RegularSide.complementary_chart`: let the dyads be independent, the factors nonzero,
  `dim U = 3`, and `t₀` a square label. Then every nonsquare label `u ∉ {b, t₀}` has both
  factors in some `S_μ`. If the label were at infinity (`l = 0`), its factors would lie in
  `span{e₂, e₃}`, and its polar part would be proportional to that of `b`. That contradicts
  `polar_proportional_false` (see [RegularTenFlatPolarSquare.md](RegularTenFlatPolarSquare.md)).
  Otherwise rescale to `l = 1`, `μ = m/l`.
* `RegularSide.chart_polar_decomp`: `polarPart(P₁P₂ᵀ) = e₀∧e₁ + μ B + μ²δ · e₂∧e₃`. Here `B` is
  the mixed alternating matrix with blocks `r`. So the polar parts of the chart planes trace the
  conic `xy + δz² = 0` in the basis `(ω_a, B, ω_b)`.

[Written proof](../../proofs/maximal_flat_polar_obstructions.pdf)
