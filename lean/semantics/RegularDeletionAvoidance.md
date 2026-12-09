# Regular deletions avoiding a covector

[Lean source](../OctonionRank/LowerBound/RegularDeletionAvoidance.lean)

All statements hold over `[Field F] [CharP F 2] [IsAlgClosed F]`, for a length-eighteen decomposition `d` with `ZornSixWise d`, `ZornNoTenFlat d`, and `ZornNoShort d`.

- **`labels_outside_separate`.** For a subspace `U` of dimension at most six and a nonzero `x`, some label `i` has `a_i ∉ U` and `a_i·x ≠ 0`.
  - At most seven first coefficients lie in `U`, because any eight span at least seven dimensions (`zorn_eight_first_rank_ge_seven`).
  - The remaining eleven or more span `Vec 8 F` (`eleven_spans_of_no_short`), so one of them is active at `x`.
- **`regular_deletion_avoiding`.** For labels `i`, `j` and a covector `w ∉ span{a_i, a_j}`, there are four labels `R` with:
  - `R` disjoint from `{i, j}`;
  - `labelKernel d.a R` a four-dimensional polar-regular subspace;
  - `w ∉ span{a_k : k ∈ R ∪ {i, j}}`.

  The four labels are chosen greedily with `labels_outside_separate`, each outside the span of `a_i`, `a_j`, `w`, and the labels already chosen. That span has dimension at most six at every step, so the choice is always possible. The choice also keeps a pairing nonzero, which makes the resulting four-space regular (`zorn_regular_quadruple_core`).

The second statement turns "the mixed covector vanishes on every such annihilator" into "the mixed covector lies in `span{a_i, a_j}`" in [DeletedPlaneMixedPair.md](DeletedPlaneMixedPair.md).

[Written proof](../../proofs/no_ten_flat_mixed_covectors.pdf)
