import OctonionRank.Results.ConditionalExactRank
import OctonionRank.LowerBound.ThirteenSingularFourExclusion
import OctonionRank.LowerBound.SingularThreeTwelveBound
import OctonionRank.LowerBound.FourCircuitExclusion
import OctonionRank.Results.FivePencilNoFiveCircuit
import OctonionRank.LowerBound.SingularSixCircuitUnconditional
import OctonionRank.LowerBound.SixWiseFlatExclusion
import OctonionRank.LowerBound.RegularTenFlatExclusion
import OctonionRank.LowerBound.RegularTenFlatCuspTerminal
import OctonionRank.LowerBound.CuspSideMain
import OctonionRank.LowerBound.CuspQuarticUnconditional
import OctonionRank.LowerBound.PairedQuadricExclusion

/-! The exclusion of polar-regular ten-label flats. The regular ten-label flat is excluded in
two stages: no side with a four-dimensional irreducible polar span, and no pair of
common-factor sides. -/

namespace OctonionRank

variable {F : Type*} [Field F] [CharP F 2] [IsAlgClosed F]

/-- No ten first coefficient vectors of a six-wise independent decomposition span six dimensions
with a polar-regular annihilator. -/
theorem zorn_no_regular_ten_flat : ZornNoRegularTenFlat F :=
  zorn_no_regular_ten_flat_of_remaining regularTenFlat_no_four_dim_side
    (regularTenFlat_no_common_factor_pair_of_cusp (regularTenFlat_cusp_side_forms F)
      regularTenFlat_cuspidal_normal_form)

end OctonionRank
