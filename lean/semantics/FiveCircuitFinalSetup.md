# The second compression

[Lean source](../OctonionRank/LowerBound/FiveCircuitFinalSetup.lean)

`conjForm f g w = f(L̄_w g)`, linear in `w`. `adjTri q b p c w₁ w₂ w₃ t` is an explicit trilinear map whose diagonal is the adjugate of the compression of `L_w` to the input `ker q ∩ ker b` and output quotient by `⟨p, c⟩`, built from the two-by-two minor `m = [[λ, μ],[τ, ω]]` of `L̄_w` (`minorDet`). `adjTri_expand`, `minorDet_expand` give the Taylor expansions; `adjLin`, `adjQuad` are the linear and quadratic coefficients.

`FiveFinal sp x i j k` packages: `x ∈ R` nonzero, `α_i(x) = 0`, distinct core labels `j, k ≠ i` with `β_j(u₀) ≠ 0`, `φ(c_k) ≠ 0`, at most one core label other than `i` vanishes at `x`, and `λ = 0` on `R`. Defined objects: `Y2 = U ∩ ker β_j`, `Z2 = V ∩ ker φ`, `proj2 t = t - z(t) p - (φ(t)/φ(c_k)) c_k`, `core2 = core \ {i,j,k}` (eight labels), `H = W ∩ ker α_i`, `adj2`, `det2`.

[Written proof](../../proofs/five_circuit_compression.pdf)
