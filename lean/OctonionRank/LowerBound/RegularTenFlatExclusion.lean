import OctonionRank.LowerBound.RegularTenFlatNoSquare

/-! The regular ten-label flat exclusion, reduced to its two remaining stages. The square-type
stage is proved in `RegularTenFlatNoSquare`. The four-dimensional stage
`RegularTenFlatNoFourDimSide` (smooth and cone polar quadrics) and the common-factor stage
`RegularTenFlatNoCommonFactorPair` remain open proof obligations. -/

namespace OctonionRank

variable {F : Type*} [Field F]

/-- `ZornNoRegularTenFlat F` from the two remaining stages. -/
theorem zorn_no_regular_ten_flat_of_remaining [CharP F 2] [IsAlgClosed F]
    (h2 : RegularTenFlatNoFourDimSide F) (h3 : RegularTenFlatNoCommonFactorPair F) :
    ZornNoRegularTenFlat F :=
  zorn_no_regular_ten_flat_of_stages regularTenFlat_no_square_side h2 h3

end OctonionRank
