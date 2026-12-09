# The concurrent case of full rank: the seven-direction count

Module: [RegularTenFlatConcurrentCount.lean](../OctonionRank/LowerBound/RegularTenFlatConcurrentCount.lean).
This is the last concurrent module of Part A. Notation: `ℓ_t = concLine t` and
`G_t = concDiag t` (see [RegularTenFlatConcurrent.md](RegularTenFlatConcurrent.md)), and `G` is
the linear map with `G ℓ_t = G_t` (see
[RegularTenFlatConcurrentHigh.md](RegularTenFlatConcurrentHigh.md)).

## Definitions

* `binaryNonzero F` is the finite set of nonzero vectors in `F³` with entries in `{0, 1}`.
* `binaryNonzero_card`: it has at most 7 elements.
* `mem_binaryNonzero`: a nonzero `{0,1}`-vector belongs to it.

## `RegularSide.conc_invertible_false`

Hypotheses:
* `CharP F 2` and `IsAlgClosed F`;
* the dyads are dependent and the factors are nonzero;
* the lower blocks are symmetric (`hproj`) and the polar parts are `e₀ ∧ ℓ_t` (`hpol`);
* `dim U = 3`;
* `G ℓ_t = G_t` for all `t`, and `det G ≠ 0`.

Conclusion: `False`.

Proof.
1. No `ℓ_t` vanishes, because with `dim U = 3` no label is square (`polarPart_ne_zero_of_three`).
2. By `conc_rel`, `G_t = κ_t ℓ_t^[2]`. Here `κ_t ≠ 0`, since `G` is invertible and `ℓ_t ≠ 0`.
3. Put `f_t = κ_t ℓ_t`. Then `G f_t = κ_t² ℓ_t^[2] = f_t^[2]`, so every `f_t` is a fixed vector
   of the Frobenius-twisted map.
4. Three of the `f_t` are independent, because the `ℓ_t` span `F³`. By `frobenius_fixed_binary`
   (see [RegularTenFlatSemilinear.md](RegularTenFlatSemilinear.md)), every `f_t` has nonzero
   binary coordinates in that basis.
5. By pigeonhole, ten labels in at most seven classes give `u₁ ≠ u₂` with the same coordinates.
   The remaining eight labels give a second pair `u₃ ≠ u₄`, disjoint from the first.
6. Equal `f` means proportional `ℓ`, hence proportional polar parts. The four polar parts of
   `u₁..u₄` lie in the plane `span{ω_{u₁}, ω_{u₃}}`.
7. By the polar four-label rule (`polar_mem_of_four`), all ten polar parts lie in that plane. So
   `dim U ≤ 2`, a contradiction.

[Written proof](../../proofs/six_label_independence_and_maximal_flats.pdf)
