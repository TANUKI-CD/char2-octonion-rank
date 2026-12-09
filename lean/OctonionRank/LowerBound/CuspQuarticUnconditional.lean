import OctonionRank.LowerBound.CuspQuarticFinal
import OctonionRank.LowerBound.CoincidentReduceMain

/-! The cuspidal normal form of the common-factor branch, unconditionally: the coincident-scroll
case is excluded by `CuspCore.coincident_false`. -/

namespace OctonionRank

variable {F : Type*} [Field F]

theorem cuspQuartic_no_coincident_scroll [CharP F 2] [IsAlgClosed F] :
    CuspQuarticNoCoincidentScroll F := fun D h => D.coincident_false h

/-- The square-root columns of a common-factor pair lie on a cuspidal quartic at ten distinct
nonzero parameters. -/
theorem regularTenFlat_cuspidal_normal_form [CharP F 2] [IsAlgClosed F] :
    RegularTenFlatCuspidalNormalForm F :=
  regularTenFlat_cuspidal_normal_form_of_no_coincident cuspQuartic_no_coincident_scroll

end OctonionRank
