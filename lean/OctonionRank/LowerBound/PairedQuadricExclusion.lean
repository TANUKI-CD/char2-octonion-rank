import OctonionRank.LowerBound.PairedQuadricTenFlat
import OctonionRank.LowerBound.PairedQuadricSmoothSmooth

/-! Stage two of the regular ten-label flat exclusion: no off-diagonal side has a
four-dimensional polar span with irreducible Pfaffian (`regular_pencil_paired_quadrics`,
`smooth_polar_pair_exclusion`, `cone_polar_pair_exclusion`,
`cone_with_common_factor_exclusion`). -/

namespace OctonionRank

variable {F : Type*} [Field F]

/-- No side of a canonical regular ten-label flat has a four-dimensional polar span with
irreducible Pfaffian. -/
theorem regularTenFlat_no_four_dim_side [CharP F 2] [IsAlgClosed F] :
    RegularTenFlatNoFourDimSide F :=
  regularTenFlat_no_four_dim_side_of fun _ _ hp h₁ h₂ =>
    RegularSide.smooth_smooth_pair_false hp h₁ h₂

end OctonionRank
