import OctonionRank.LowerBound.SingularSixCircuitReduction

namespace OctonionRank

variable {F : Type*} [Field F]

/-- No six-label circuit of first coefficients has a totally singular annihilator, given the
twelve-label singular three-space bound, five-wise independence, and the mixed-rank exclusion
`ZornNoMixedSingularSixCircuit`. The hypotheses `ZornNoThirteenLabelSingularFour` and
`ZornNoFourCircuit` are not needed. -/
theorem zorn_no_singular_six_circuit [CharP F 2] [IsAlgClosed F]
    (h12 : ZornSingularThreeUsesTwelve F) (h5 : ZornNoFiveCircuit F)
    (hM : ZornNoMixedSingularSixCircuit F) : ZornNoSingularSixCircuit F :=
  zorn_no_singular_six_circuit_of_no_mixed h12 h5 hM

end OctonionRank
