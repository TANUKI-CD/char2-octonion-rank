# The concurrent case of full rank: linear diagonal and singular map

Module: [RegularTenFlatConcurrentHigh.lean](../OctonionRank/LowerBound/RegularTenFlatConcurrentHigh.lean).
This is the second concurrent module of Part A. See
[RegularTenFlatConcurrent.md](RegularTenFlatConcurrent.md) for the notation `ℓ_t = concLine t`
and `G_t = concDiag t`, and [RegularTenFlatIndependent.md](RegularTenFlatIndependent.md) for the
overall structure.

## Statements

* `exists_three_independent`: if a family in `F³` spans `F³`, three of its members are
  independent.
* `RegularSide.mem_alt_of_three`: let the dyads be dependent and `dim U = 3`. Then every element
  of the dyad span with zero polar part is alternating. By rank–nullity
  ([RegularTenFlatDims.md](RegularTenFlatDims.md)), the polar kernel in `J` has dimension at most
  `9 - 3 = 6`, and it contains the six-dimensional alternating space.
* `RegularSide.conc_diag_linear`: the main statement, below.
* `RegularSide.conc_singular_false`: the singular case, below.

For `conc_diag_linear`, suppose the dyads are dependent, every polar part is `e₀ ∧ ℓ_t`
(`hpol`), and `dim U = 3`. Then there is a `3 × 3` matrix `G` with `G ℓ_t = G_t` for every label.

Proof. Pick three labels `T k` whose `ℓ` form a basis, and write `ℓ_t = ∑ c_k ℓ_{T k}`. Then
`dyad_t - ∑ c_k dyad_{T k}` has zero polar part. By `mem_alt_of_three` it is alternating, so its
diagonal vanishes. Hence `G_t = ∑ c_k G_{T k}`. Take `G` to send each `ℓ_{T k}` to `G_{T k}`.

For `conc_singular_false`, suppose the lower blocks are symmetric (`hproj`), `G ℓ_t = G_t` for
all `t`, and `det G = 0`. This is impossible. Take `ν ≠ 0` with `νᵀ G = 0` and `r = √ν`
coordinatewise. Then `∑ νᵢ G_t i = 0`. With the symmetric lower block, this equals
`(r · x̄_t)(r · ȳ_t)`, where `x̄, ȳ` are the coordinates `1..3`. So `l = (0, r)` kills `x_t` or
`y_t` at each label. Choose `m = e_{j+1}` with `j ≠ i₀`, where `r_{i₀} ≠ 0`. Symmetry gives
`y_t(j+1) (r·x̄_t) = x_t(j+1) (r·ȳ_t)`. So whenever `l·y_t = 0` and `l·x_t ≠ 0`, also
`m·y_t = 0`. Thus `(l·x_t)(m·y_t) = 0` for all `t`, and `(l, m)` is a cross pair
(`cross_pair_false`).

[Written proof](../../proofs/six_label_independence_and_maximal_flats.pdf)
