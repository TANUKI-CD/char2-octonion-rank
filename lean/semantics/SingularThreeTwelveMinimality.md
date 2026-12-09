# Removing a label from a restriction along a radical

[SingularThreeTwelveMinimality.lean](../OctonionRank/LowerBound/SingularThreeTwelveMinimality.lean) works with an arbitrary tensor `T`, a decomposition `d`, and a matrix `A` whose columns span the first-input subspace being restricted. The active labels are `subspaceSupport d.a (range A)`, counted by position.

`restrict_rank_succ_le_of_second_radical` assumes a second input `y0` with `eval T (A x) y0 = 0` for every `x`. If some active label `i` has `dot (d.b i) y0 ≠ 0`, the conclusion is `tensorRank (restrictTensor T A) + 1 ≤ #active labels`. The proof replaces every second factor `b_t` by `b_t - (b_t(y0)/b_i(y0)) b_i`. This equals evaluating the old factors at `y - (b_i(y)/b_i(y0)) y0`, and the restricted tensor does not change because `y0` is a radical. The new factor of `i` is zero, so the remaining active labels other than `i` give a decomposition of the restricted tensor (`stt_tensorRank_le_of_eval_subset`).

`restrict_rank_succ_le_of_output_radical` is the output version. The covector `z0` kills every output of the restriction, and an active label with `dot z0 (d.c i) ≠ 0` is removed by replacing `c_t` with `c_t - (z0(c_t)/z0(c_i)) c_i`. The correction term is a multiple of `c_i` whose coefficient is `z0` applied to the restricted output, hence zero.

These are minimality statements: in a decomposition of a restriction of minimum length, every active label has its opposing factors in the concise spaces. The Lean statements are rank inequalities, which is what the callers combine with lower bounds.

[Written proof](../../proofs/singular_three_space_gale_poles.pdf)
