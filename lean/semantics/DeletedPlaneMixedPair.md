# The mixed relations and the no-ten-flat case

[Lean source](../OctonionRank/LowerBound/DeletedPlaneMixedPair.lean) · [Written proof](../../proofs/no_ten_flat_mixed_covectors.pdf)

All statements hold over `[Field F] [CharP F 2] [IsAlgClosed F]`, for a length-eighteen decomposition `d` with `ZornSixWise d`, `ZornNoTenFlat d`, and `ZornNoShort d`.

## Vanishing on a deleted plane

`mixed_pair_on_deleted_plane` takes:
- four labels `R` with polar-regular four-dimensional annihilator `H`;
- two further labels `i ≠ j`.

It shows that `M_{b_i}(c_i)` and `M_{b_i}(c_j)` vanish on the two-dimensional annihilator `P` of `R ∪ {i, j}`.

- **Activity.** Every nonzero null `p ∈ P` is inactive on the six labels of `R ∪ {i, j}`. It is active on at least twelve labels (`twelve_active_of_no_short`), so its inactive labels are exactly those six.
- **Null points.** Tangent directions `y` and `z` for `p` chosen in `H` are killed by the labels of `R`. So `field_tangent_mixed_test` ([TangentMixedPair.md](TangentMixedPair.md)) gives the vanishing at `p`.
- **Other points.** Over an algebraically closed field `P` contains a nonzero null `p`. For `w ∈ P`:
  - If `B(p,w) ≠ 0`, then `w = q + tp` with `q ∈ P` null and nonzero, and the vanishing at `p` and `q` gives it at `w`.
  - If `B(p,w) = 0`, then `w` is a first-order direction at `p`, and `mixed_pair_at_tangent_direction` ([DualTangentMixedPair.md](DualTangentMixedPair.md)) gives the vanishing at `w`.

## The mixed relations

`mixed_coefficients_of_no_short` proves `M_{b_i}(c_j) ∈ span{a_i, a_j}` for all `i` and `j`.

- **`i ≠ j`.** If `M_{b_i}(c_k)`, for `k ∈ {i, j}`, were outside `span{a_i, a_j}`, `regular_deletion_avoiding` ([RegularDeletionAvoidance.md](RegularDeletionAvoidance.md)) would give a regular deletion `R` with `M_{b_i}(c_k) ∉ span{a_l : l ∈ R ∪ {i, j}}`. But `M_{b_i}(c_k)` vanishes on the annihilator of `R ∪ {i, j}`, so it lies in that span.
- **`i = j`.** Choose `j` with `a_j` outside `span{a_i, M_{b_i}(c_i)}` (`labels_outside_separate`). Then `M_{b_i}(c_i)` lies in `span{a_i, a_j}` by the first case and in `span{a_i, M_{b_i}(c_i)}`, hence in `span{a_i}`.

## The case

```lean
theorem zorn_noTenFlat_impossible_of_no_short
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (hS : ZornSixWise d) (hN : ZornNoTenFlat d) (hShort : ZornNoShort d) : False
```

This is `mixed_coefficients_impossible` ([MixedCoefficientRelations.md](MixedCoefficientRelations.md)) applied to these relations. Together with [FourActiveExclusion.md](FourActiveExclusion.md), it excludes every length-eighteen decomposition in which all six-label sets are independent and every ten labels span at least seven dimensions in each family.
