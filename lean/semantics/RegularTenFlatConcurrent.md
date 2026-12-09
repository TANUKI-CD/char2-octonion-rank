# The concurrent case: setup and low rank

Module: [RegularTenFlatConcurrent.lean](../OctonionRank/LowerBound/RegularTenFlatConcurrent.lean).
This is the first of three modules for the concurrent case of Part A
([RegularTenFlatIndependent.md](RegularTenFlatIndependent.md)). The others are
[RegularTenFlatConcurrentHigh.md](RegularTenFlatConcurrentHigh.md) and
[RegularTenFlatConcurrentCount.md](RegularTenFlatConcurrentCount.md). The definitions
`concLine`, `concDiag`, and the relation `conc_rel` are also used in `RegularTenFlatPolarClass`
and in the paired-quadric modules `PairedQuadricSmoothCFMain` and `PairedQuadricConeCF`.

## Setting

The common vector of all nonsquare factor planes has been placed at `e₀` by a congruence (see
[RegularTenFlatCongruence.md](RegularTenFlatCongruence.md)). The hypothesis is
`hconc : ∀ t, PairIndependent (x t) (y t) → e₀ ∈ span{x t, y t}`. Coordinates `1, 2, 3` form the
quotient `F⁴ / k e₀`. They are indexed by `i.succ` for `i : Fin 3`.

## Definitions

* `firstRowAlt v` is the alternating matrix with first row `(0, v₀, v₁, v₂)` and zero lower
  `3 × 3` block, which is the bivector `e₀ ∧ v`. `firstRowAltLin` is the same map as an
  injective linear map.
* `RegularSide.concLine t i = x_t 0 · y_t (i+1) + x_t (i+1) · y_t 0`, the first row of the polar
  part. This is `ℓ_t` of the written Lemma `concurrent`.
* `RegularSide.concDiag t i = x_t (i+1) · y_t (i+1)`, the diagonal of the projected dyad
  modulo `e₀`. This is `G_t` of the written Lemma `concurrent`.

## Statements

* `conc_proj`: under `hconc` and nonzero first factors, the lower `3 × 3` block of every dyad is
  symmetric: `x_t(i+1) y_t(j+1) = x_t(j+1) y_t(i+1)`. For nonsquare labels both factors become
  proportional modulo `e₀`. For square labels `y = c x`.
* `conc_polar`: the polar part of every dyad is `firstRowAlt (concLine t)`, so `U ⊆ e₀ ∧ k⁴`.
* `conc_rel`: `G_i ℓ_j² = G_j ℓ_i²` for all `i, j`. So `G_t ∥ ℓ_t^[2]` whenever `ℓ_t ≠ 0`.
  This is the coordinate form of the split condition `g(r) ∧ ℓ(r)^[2] = 0` used in the
  common-factor analysis.
* `polarSpan_eq_firstRow` and `finrank_polarSpan_firstRow`: `U` is the image of `span{ℓ_t}`, so
  `dim U = dim span{ℓ_t}`.
* `conc_low_false_of_card`: suppose at most three labels are square, the lower blocks are
  symmetric, and `dim span{ℓ_t} < 3`. This is impossible. Take `ν ≠ 0` orthogonal to all `ℓ_t`
  and `l = (0, ν)`. For a nonsquare label, `ℓ_t i · (l·x_t) = x_t(i+1) · (ν·ℓ_t) = 0`, and
  similarly for `y_t`. Choosing `ℓ_t i ≠ 0` puts all nonsquare factors in `ker l`, and
  `coplanar_false_of_card` applies.
* `conc_low_false`: the same for dependent dyads, with the square count from
  `square_card_le_three`.

[Written proof](../../proofs/six_label_independence_and_maximal_flats.pdf) · [Written proof](../../proofs/maximal_flat_polar_obstructions.pdf)
