# Complementary case with a square label: kernel lemmas

Module: [RegularTenFlatPolarSquare.lean](../OctonionRank/LowerBound/RegularTenFlatPolarSquare.lean).
This is the first of four modules for `RegularSide.complementary_three_false`. The others are
`RegularTenFlatPolarSquareAlg`, `RegularTenFlatPolarSquareMain`, and
`RegularTenFlatPolarSquareFinal`. The overall argument is described in
[RegularTenFlatPolarSquareFinal.md](RegularTenFlatPolarSquareFinal.md) and summarized in
[RegularTenFlatPolarClass.md](RegularTenFlatPolarClass.md).

The module docstring describes the whole degree argument. This file contains only the three
linear-algebra lemmas below. The polynomial part is in `RegularTenFlatPolarSquareAlg` and
`RegularTenFlatPolarSquareFinal`.

## Statements

Common hypotheses: independent dyads (`hind`), nonzero factors, and `dim U = 3`.

* `polar_ker_mem_of_square`: let `t₀` be a square label. Every `M ∈ J` with `polarPart M = 0`
  satisfies `M - c dyad_{t₀} ∈ Alt` for some `c`. So the polar kernel in `J` is exactly
  `Alt ⊕ k·dyad_{t₀}`, since by rank–nullity it has dimension `10 - 3 = 7`.
* `sum_three_labels` is a finite-sum helper.
* `dyad_three_alt_false`: for three distinct labels and `α ≠ 0`,
  `α dyad_u + β dyad_v + γ dyad_w` is never alternating. This is `coeff_eq_zero_of_alt_four`.
* `polar_proportional_false`: suppose `t₀` is square, and `u ≠ v` are labels different from
  `t₀` with `polarPart dyad_u = κ · polarPart dyad_v`. This is impossible.
  `dyad_u - κ dyad_v` has zero polar part, so it lies in `Alt + k dyad_{t₀}`. That gives an
  alternating combination of three dyads with coefficient 1 on `u`.

## Meaning

`polar_proportional_false` says that, in the presence of the square label, the nonsquare labels
have pairwise distinct polar directions. The final module uses it to show that the chart parameter `μ` is injective on the eight labels other than `b` and `t₀`.
It also uses it to rule out a second label at the plane at infinity (`complementary_chart`).

[Written proof](../../proofs/maximal_flat_polar_obstructions.pdf)
