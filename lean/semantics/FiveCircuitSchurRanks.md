# Rank estimates for the Schur inequality

[Lean source](../OctonionRank/LowerBound/FiveCircuitSchurRanks.lean)

`completedWeights a` replaces each zero weight by one. `schur_comparison_rank_add_le` says `rank K0 + dim ker (C ∘ D' ∘ B) ≤ dim ker C` with `D' = diag(completedWeights a)`, provided `B` is injective and each inactive label has a zero Gale row on one of the two sides (mixed sides allowed). The image of `ker(C D' B)` under `D' B` lies in `ker K0`.

`completed_slice_kernel_ge_of_columns`: if the inactive output columns lie in the image of the base slice `A0 = C D_a B`, then `rank A0 + dim ker(C D' B) ≥ dim Y`. `completed_slice_kernel_ge_of_vanishing`: if every inactive label vanishes on `ker A0`, then `ker A0 ≤ ker(C D' B)`. These are the input-side and output-side ways to bound `rank K0 ≤ dim ker C - dim ker A0`, which is the Smith-free replacement of the determinant-order count.

`finrank_ker_diagonal_comp_le`: `dim ker(D_a ∘ B) ≤ #inactive` for injective `B`. `schur_lead_rank_ge`: if `C ∘ D_a` is surjective then `rank G0 ≤ rank X0 + dim ker(D_a ∘ B)`.

[Written proof](../../proofs/null_radical_schur_obstruction.pdf)
