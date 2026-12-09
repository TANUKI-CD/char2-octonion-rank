# Schur hypotheses for the second compression

[Lean source](../OctonionRank/LowerBound/FiveCircuitFinalHyps.lean)

`det0_ne`: `det m(x) = -μ(x) τ(x) ≠ 0` because `λ(x) = 0`. `norm_det_expand`: `N(x+sw) det m(x+sw)` has order two in `s` with quadratic coefficient `N(w) det m(x)` (for `w ∈ W`, `x` radical null). `hFwd`, `hBwd`: the order 0, 1, 2 coefficient identities in both orders, by quartic extraction. `finrank_inf_functional_ker` is a dimension helper.

[Written proof](../../proofs/five_circuit_compression.pdf)
