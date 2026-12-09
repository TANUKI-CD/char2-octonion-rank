# The six-circuit exclusion without residual hypotheses

All three theorems assume `[Field F] [CharP F 2] [IsAlgClosed F]`.
- `zorn_no_mixed_singular_six_circuit_unconditional : ZornNoMixedSingularSixCircuit F`
- `zorn_no_singular_six_circuit_of_five (h5 : ZornNoFiveCircuit F) : ZornNoSingularSixCircuit F`
- `zorn_no_singular_six_circuit_unconditional : ZornNoSingularSixCircuit F`

The conclusion is the target proposition `ZornNoSingularSixCircuit F` of lean/OctonionRank/Statements/ExclusionStatements.lean. No six-label circuit of first coefficients of a length-18 decomposition has a totally singular annihilator. The proofs combine:
- the conditional theorem `zorn_no_singular_six_circuit h12 h5 hM` (SingularSixCircuitExclusion);
- `zorn_singular_three_uses_twelve` (SingularThreeTwelveBound);
- `zorn_no_mixed_singular_six_circuit` (SingularSixCircuitMixedCanonical);
- `zorn_no_five_circuit_unconditional` (Results/FivePencilNoFiveCircuit).

The axioms are `propext`, `Classical.choice`, `Quot.sound`. The conditional theorem in SingularSixCircuitExclusion is kept with its original signature, because Results/ExactRankCheckpoint uses it.

[Written proof](../../proofs/singular_six_circuit_supports.pdf)
