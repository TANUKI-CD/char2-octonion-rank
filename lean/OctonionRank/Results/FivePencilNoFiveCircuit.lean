import OctonionRank.LowerBound.FivePencilExclusion
import OctonionRank.LowerBound.SingularThreeTwelveBound
import OctonionRank.LowerBound.ThirteenSingularFourExclusion

/-! Unconditional exclusion of five-label circuits of first coefficients in a length-eighteen
decomposition of the Zorn tensor over an algebraically closed field of characteristic two. -/

namespace OctonionRank

variable {F : Type*} [Field F] [CharP F 2] [IsAlgClosed F]

/-- A totally singular pencil annihilated by a dependent five-label set uses at least ten
labels. -/
theorem zorn_five_circuit_null_pencil_unconditional : ZornFiveCircuitNullPencil F :=
  zorn_five_circuit_null_pencil zorn_no_thirteen_label_singular_four
    zorn_singular_three_uses_twelve

/-- **No five-label circuit.** Every five first coefficient vectors of a length-eighteen
decomposition are linearly independent. -/
theorem zorn_no_five_circuit_unconditional : ZornNoFiveCircuit F :=
  zorn_no_five_circuit_of_singular_bounds zorn_no_thirteen_label_singular_four
    zorn_singular_three_uses_twelve

end OctonionRank
