# The eleven-term compression

[Lean source](../OctonionRank/LowerBound/FiveCircuitCompressed.lean)

`FiveSparse d E u v e₁ e₂ y z` packages the frame, total singularity of `R`, and the data of `cor_five_singular`. With `q = d.b e₁`, `p = d.c e₂`: `U = ker q`, `V = ker z`, `core = (univ \ E) \ {e₁, e₂}` (eleven labels), `proj t = t - z(t) p`, `lam w = q(L̄_w p)` (denoted `λ(w)` below), `adj w t = λ(w) L̄_w t - q(L̄_w t) L̄_w p`.

`slice_eq`: for `w ∈ W` and `t ∈ U`, the core labels compute `P(L_w t)`. `slice_adj` and `adj_slice`: `P L_w Adj(w) = N(w) λ(w)` on `V` and `Adj(w) P L_w = N(w) λ(w)` on `U`, for every `w` (the second uses `q(t) = 0`).

[Written proof](../../proofs/five_circuit_compression.pdf)
