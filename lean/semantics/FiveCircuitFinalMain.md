# The final contradiction of thm:no-five

[Lean source](../OctonionRank/LowerBound/FiveCircuitFinalMain.lean)

`adj2_kernel`: on `Z2`, `ker Adj(x) = im L_x`. `FiveFinal.impossible`: the Schur hypotheses hold with polarization pair `p' = u - α_i(u) r₁`, `q' = v - α_i(v) r₁` in `H`; `B` is injective and `C` surjective at a good point `x + s(p'+q')`; `dim Y2 = dim Z2 = 6`, `dim ker C = 2`, `dim ker A_x = 2`, `rank A_x = 4`, `rank Adj(x) = 2`, with both exactness relations. At most one of the eight labels (`ℓ`) is inactive at `x`. No inactive label: input count gives `2 + 12 ≤ 12`. One inactive label: a zero Gale row on both sides is impossible (the input `y_ℓ ∈ ker A_x = im Adj(x)` would force `α_ℓ ≡ 0` on `H`); on neither side the slice would have rank at least five; input side only gives `2 + 12 ≤ 13`; output side only gives `1 ≤ 0`.

[Written proof](../../proofs/five_circuit_compression.pdf)
