import OctonionRank.LowerBound.SingularThreeTwelveWide
import OctonionRank.LowerBound.SingularThreeTwelveGaleSeven

/-! Every totally singular three-dimensional input space of a rank-eighteen decomposition of the
Zorn tensor over an algebraically closed field of characteristic two retains at least twelve
labels. Narrow extras are excluded elementarily. Wide extras are excluded by the graded pole
bound for seven and eight output dimensions. -/

namespace OctonionRank

variable {F : Type*} [Field F]

/-- Every totally singular three-space retains at least twelve labels. -/
theorem zorn_singular_three_uses_twelve [CharP F 2] [IsAlgClosed F] :
    ZornSingularThreeUsesTwelve F :=
  zorn_singular_three_uses_twelve_of_graded stt_zorn_graded_pole_bound

/-- The wide case is excluded. -/
theorem zorn_no_eleven_label_wide_extras [CharP F 2] [IsAlgClosed F] :
    ZornNoElevenLabelWideExtras F :=
  zorn_no_eleven_label_wide_extras_of_graded stt_zorn_graded_pole_bound

end OctonionRank
