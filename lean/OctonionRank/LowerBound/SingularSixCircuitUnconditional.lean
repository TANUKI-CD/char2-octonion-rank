import OctonionRank.LowerBound.SingularSixCircuitMixedCanonical
import OctonionRank.LowerBound.SingularSixCircuitExclusion
import OctonionRank.Results.FivePencilNoFiveCircuit

/-! The totally singular six-circuit exclusion without residual hypotheses: the mixed ranks
`(7,8)` are excluded by the graded pole bound (`SingularSixCircuitMixedCanonical`), the
twelve-label bound and five-wise independence are proved. -/

namespace OctonionRank

variable {F : Type*} [Field F] [CharP F 2] [IsAlgClosed F]

/-- The mixed ranks `(7,8)` do not occur for a totally singular six-circuit annihilator. -/
theorem zorn_no_mixed_singular_six_circuit_unconditional : ZornNoMixedSingularSixCircuit F :=
  zorn_no_mixed_singular_six_circuit zorn_no_five_circuit_unconditional

/-- No six-label circuit of first coefficients has a totally singular annihilator, given only
five-wise independence. -/
theorem zorn_no_singular_six_circuit_of_five (h5 : ZornNoFiveCircuit F) : ZornNoSingularSixCircuit F :=
  zorn_no_singular_six_circuit zorn_singular_three_uses_twelve h5 (zorn_no_mixed_singular_six_circuit h5)

/-- **No totally singular six-circuit.** No six-label circuit of first coefficients of a
length-eighteen decomposition has a totally singular annihilator. -/
theorem zorn_no_singular_six_circuit_unconditional : ZornNoSingularSixCircuit F :=
  zorn_no_singular_six_circuit_of_five zorn_no_five_circuit_unconditional


end OctonionRank
