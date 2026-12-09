# Theorem thm:lambda

[Lean source](../OctonionRank/LowerBound/FiveCircuitLambdaMain.lean)

`lam_eq_zero_of_active`: if `x ∈ R` and all eleven core labels are active at `x`, then `λ(x) = 0`. Proof: assuming `λ(x) ≠ 0`, the coefficient identities at `x` (scalar `N λ` of order two with quadratic coefficient `λ(x) N(w)`) satisfy the hypotheses of `schur_polarized_rank_bound` on `U → V`; `B` is injective and `C` surjective at a regular point with `λ ≠ 0` (`exists_good_point`); `rank Adj(x) = 3` because its kernel is `im L_x` (`adj_kernel`); `dim ker A_x = 3` because `ker A_x = ker L_x ∩ U` and `y ∈ ker L_x \ U`. Then `3 ≤ rank X0 ≤ 2 rank K0 ≤ 2(4 - 3)`.

`lam_vanishes`: `λ = 0` on all of `R`, by choosing a radical point active on the core labels and with `λ ≠ 0` (finitely many nonzero linear forms on the pencil `R`). This is `thm:lambda` of `five_circuit_compression.tex`.

[Written proof](../../proofs/five_circuit_compression.pdf)
