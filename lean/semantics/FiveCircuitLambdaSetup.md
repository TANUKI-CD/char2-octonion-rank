# Linear structure of the compressed adjugate

[Lean source](../OctonionRank/LowerBound/FiveCircuitLambdaSetup.lean)

`λ` is linear (`lamLin`). `adj1 x w t` is the linear Taylor coefficient of `Adj` at `x` in direction `w`, and `adj_expand` proves `Adj(x+sw) = Adj(x) + s adj1(w) + s² Adj(w)`. `adjMap`, `adj1Map` package these as linear maps `V → U`, the latter linear in `w ∈ W`.

[Written proof](../../proofs/five_circuit_compression.pdf)
