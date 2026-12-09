import OctonionRank.LowerBound.SingularSixCircuitSevenSeven

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

/-- The totally singular six-circuit exclusion follows from the twelve-label singular three-space
bound, five-wise independence, and the mixed-rank exclusion. -/
theorem zorn_no_singular_six_circuit_of_no_mixed [Infinite F]
    (h12 : ZornSingularThreeUsesTwelve F) (h5 : ZornNoFiveCircuit F)
    (hM : ZornNoMixedSingularSixCircuit F) : ZornNoSingularSixCircuit F := by
  intro d S hS hWN
  obtain ⟨d',hK,hR⟩ := zorn_transport_singular_three_to_canonical d S
    (zorn_six_circuit_labelKernel_finrank d.a S hS) hWN
  have hS' : ZornSixLabelCircuit d'.a S :=
    ⟨hS.1,(hR S).1.trans hS.2.1,fun i hi => (hR _).1.trans (hS.2.2 i hi)⟩
  exact zorn_canonical_singular_six_circuit_false h12 h5 hM d' S hS' hK

end OctonionRank
