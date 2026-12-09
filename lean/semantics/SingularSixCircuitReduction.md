# Reduction of the totally singular six-circuit exclusion

`zorn_no_singular_six_circuit_of_no_mixed [Infinite F] (h12 : ZornSingularThreeUsesTwelve F) (h5 : ZornNoFiveCircuit F) (hM : ZornNoMixedSingularSixCircuit F) : ZornNoSingularSixCircuit F`.

Given any decomposition and six-circuit with totally singular annihilator, `zorn_transport_singular_three_to_canonical` produces a decomposition with the same label-span ranks whose annihilator is `⟨e₀,e₁,e₂⟩`. The circuit condition is a condition on ranks, so it carries over. `zorn_canonical_singular_six_circuit_false` then gives the contradiction. The hypotheses `ZornNoThirteenLabelSingularFour` and `ZornNoFourCircuit` of the original assignment are not used. Four-wise independence follows from five-wise independence, and a four-space retaining exactly thirteen labels would make five labels dependent. The only remaining input beyond the parallel targets is `ZornNoMixedSingularSixCircuit`.

[Written proof](../../proofs/singular_six_circuit_supports.pdf)
