# Totally singular six-circuit exclusion (conditional form)

`zorn_no_singular_six_circuit [CharP F 2] [IsAlgClosed F] (h12 : ZornSingularThreeUsesTwelve F) (h5 : ZornNoFiveCircuit F) (hM : ZornNoMixedSingularSixCircuit F) : ZornNoSingularSixCircuit F`

The conclusion is exactly the target proposition of lean/OctonionRank/Statements/ExclusionStatements.lean. Take any length-18 decomposition and any six-label set `S` that is a circuit of first coefficients (`ZornSixLabelCircuit d.a S`: six labels, rank five, every five-label deletion of rank five). Then the annihilator `labelKernel d.a S` is not totally singular. The proof is `zorn_no_singular_six_circuit_of_no_mixed` (see SingularSixCircuitReduction.md). The algebraic closure is used only to supply `Infinite F`.

The assignment allowed the hypotheses `ZornNoThirteenLabelSingularFour`, `ZornSingularThreeUsesTwelve`, `ZornNoFourCircuit`, and `ZornNoFiveCircuit`. The first and third are dropped as unnecessary. The extra hypothesis `ZornNoMixedSingularSixCircuit F` (defined in SingularSixCircuitSetup) says that the opposing ranks `(7,8)` on the twelve local labels do not occur.

**All hypotheses are now discharged.** `ZornNoMixedSingularSixCircuit F` is proved in SingularSixCircuitMixedCanonical (`zorn_no_mixed_singular_six_circuit h5`), formalizing Theorem no-short in its rank-`(7,8)` case and the mixed-rank theorem of proofs/singular_six_circuit_supports.tex through the graded pole bound. SingularSixCircuitUnconditional gives `zorn_no_singular_six_circuit_of_five` and `zorn_no_singular_six_circuit_unconditional`. This module keeps its original signature because Results/ExactRankCheckpoint uses it.

[Written proof](../../proofs/singular_six_circuit_supports.pdf)
