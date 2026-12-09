# Complementary case with three-dimensional polar span

Module: [RegularTenFlatPolarSquareFinal.lean](../OctonionRank/LowerBound/RegularTenFlatPolarSquareFinal.lean).
Main theorem: `RegularSide.complementary_three_false`. It uses the preparatory modules
[RegularTenFlatPolarSquare.md](RegularTenFlatPolarSquare.md),
[RegularTenFlatPolarSquareAlg.md](RegularTenFlatPolarSquareAlg.md), and
[RegularTenFlatPolarSquareMain.md](RegularTenFlatPolarSquareMain.md). Its caller is
`RegularSide.polar_classification` (see [RegularTenFlatPolarClass.md](RegularTenFlatPolarClass.md)).

## Statement

`complementary_three_false` takes:
* `CharP F 2` and `IsAlgClosed F`;
* `hind`: the ten dyads are linearly independent;
* nonzero factors `x_t, y_t`;
* labels `a, b` with `x_a = e₀`, `y_a = e₁`, `x_b = e₂`, `y_b = e₃`;
* `dim U = 3`.

It concludes `False`. So a side with independent dyads and three-dimensional polar span has no
two complementary factor planes. The caller reaches the coordinate form by congruence. Together
with the meeting-plane analysis, this gives the common-factor conclusion in dimension three.

## Auxiliary definitions

* `chartPhi₁ r₀₂ r₁₂ μ v = v₂ - μ²(r₁₂² v₀ + r₀₂² v₁)` and the analogous `chartPhi₂` are the two
  linear "chart equations". A diagonal vector `v = ρ^[2]` satisfies both iff `ρ ∈ S_μ`
  (`mem_chart_of_sq`). Linearity: `chartPhi₁_add`, `chartPhi₁_smul`, and likewise for
  `chartPhi₂`.
* `chartPhi_diag`: on the diagonal `ε (P₁⊙P₂) + a P₁^[2] + b P₂^[2]` of a chart dyad, the chart
  equations take the values `ε μ² r₁₂r₀₂` and `ε μ² r₁₃r₀₃`. The square parts drop out.
* `mem_chart_infinity`: a vector with `ρ₀ = ρ₁ = 0` lies in the plane at infinity.

## Proof

1. **Structure.** `complementary_canonical_structure` gives the nondegenerate block `r` (see
   [RegularTenFlatComplementary.md](RegularTenFlatComplementary.md)). The mixed-block functional
   `f` is nonzero on an alternating matrix, so `f(dyad_{t₀}) ≠ 0` for some `t₀`. `f` kills every
   nonsquare dyad, so `t₀` is square. It is the only square (`square_unique_of_three`). Its factor
   `ρ = x_{t₀}` lies in no `S_μ` and not in the plane at infinity, since otherwise `f` would kill
   `dyad_{t₀}` too.
2. **Chart data.** The eight labels `u ∉ {b, t₀}` have chart parameters `μ_u` and factors in
   `S_{μ_u}` (`complementary_chart`). Their polar parts are `ε_u · Pc(μ_u)` with `ε_u ≠ 0`.
   `μ` is injective by `polar_proportional_false`.
3. **Diagonals.** Fix `u₁` with `μ_{u₁} ≠ 0` and put `d_B = (μ_{u₁}ε_{u₁})⁻¹ diag(dyad_{u₁})`.
   Let `d₀` be the diagonal of the square dyad. A suitable combination of `dyad_u`, `dyad_a`,
   `dyad_b`, and `dyad_{u₁}` has zero polar part, by `chart_polar_decomp`. So it lies in
   `Alt + k dyad_{t₀}` (`polar_ker_mem_of_square`). The diagonals of `dyad_a` and `dyad_b`
   vanish. Hence `diag(dyad_u) = ε_u μ_u d_B + κ_u d₀`.
4. **Polynomials.** Applying the chart equations gives `ε_u A_i(μ_u) = κ_u B_i(μ_u)`. Here
   `A_i` has degree at most 3 and `B_i = b_{i0} + b_{i2}X²` comes from `d₀`.
   `H = A₁B₂ - A₂B₁` has degree at most 5 and vanishes at the eight distinct `μ_u`, so `H = 0`.
5. **Coprimality.** A common root `m` of `B₁, B₂` would put `ρ` in `S_m` (`mem_chart_of_sq`).
   If `b₁₂ = b₂₂ = 0`, then `ρ₀ = ρ₁ = 0`, so `ρ` is at infinity. Hence `Δ ≠ 0`, and
   `even_quadratic_quotient` gives `κ_u = ε_u(k₀ + k₁μ_u)`.
6. **Dependence.** Among four of the eight labels the vectors `(1, μ, μ²)` are dependent, with
   coefficients `g`. Then `∑ (g_k/ε_k) dyad_k` has zero polar part, from
   `Pc(μ) = ω_a + μB + μ²δω_b`, and zero diagonal, from step 3. So it is alternating.
   `coeff_eq_zero_of_alt_four` forces `g = 0`, a contradiction.

[Written proof](../../proofs/maximal_flat_polar_obstructions.pdf)
