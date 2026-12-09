# Complementary case with a square label: algebraic lemmas

Module: [RegularTenFlatPolarSquareAlg.lean](../OctonionRank/LowerBound/RegularTenFlatPolarSquareAlg.lean).
This module supports `RegularSide.complementary_three_false`. See
[RegularTenFlatPolarSquareFinal.md](RegularTenFlatPolarSquareFinal.md).

## Statements

* `vmul u v` is the coordinatewise product `(uᵢ vᵢ)ᵢ`.
* `polarPart_combination`: in characteristic two, for factors in a plane `span{P, Q}`,
  `polarPart((p₁P + p₂Q)(q₁P + q₂Q)ᵀ) = (p₁q₂ + p₂q₁) · polarPart(P Qᵀ)`. So the polar part of a
  dyad in a fixed plane is a fixed bivector times the scalar `ε = p₁q₂ + p₂q₁`.
* `diag_combination`: the diagonal of the same dyad is
  `ε · (P ⊙ Q) + p₁q₁ · P^[2] + p₂q₂ · Q^[2]`.
* `even_quadratic_quotient`: the main statement, below.

For `even_quadratic_quotient`, let `B₁ = b₁₀ + b₁₂X²` and `B₂ = b₂₀ + b₂₂X²`, with
`Δ = b₁₀b₂₂ - b₁₂b₂₀ ≠ 0`. Let `A₁, A₂ ∈ F[X]` have degree at most 3 and satisfy
`A₁B₂ = A₂B₁`. Then there are `k₀, k₁` with `A₁ = (k₀ + k₁X) B₁` and `A₂ = (k₀ + k₁X) B₂`.

Proof. Set `κ = Δ⁻¹(b₂₂A₁ - b₁₂A₂)`. Then `κBᵢ = Aᵢ`, using `b₂₂B₁ - b₁₂B₂ = Δ`. A degree
count against a `Bᵢ` of degree exactly 2 gives `deg κ ≤ 1`.

## Meaning

The lemma is used in the affine chart `μ = t/s`. The two coordinates of the projected `r²` are the
even quadratics `B₁, B₂` in `μ`, and the condition `Δ ≠ 0` says that they have no common zero. In
characteristic two over an algebraically closed field, `Bᵢ` is the square of a linear form, and
`Δ = 0` exactly when `B₁, B₂` are dependent or share a root. After normalization by `ε`, the
multiplier `κ` becomes the affine function `κ/ε = k₀ + k₁μ` in the chart. The caller (`complementary_three_false`) has already split off the term
`ε μ d_B`, so no `μ²` term remains.

[Written proof](../../proofs/maximal_flat_polar_obstructions.pdf)
