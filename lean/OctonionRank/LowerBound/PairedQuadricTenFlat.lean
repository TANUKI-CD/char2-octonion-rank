import OctonionRank.LowerBound.PairedQuadricFourDim
import OctonionRank.LowerBound.RegularTenFlatStages

/-! The four-dimensional side stage for canonical regular ten-label flats, given the
smooth–smooth exclusion for Hodge-paired sides. -/

namespace OctonionRank

open Module Matrix RegularSide

variable {F : Type*} [Field F]

/-- `RegularTenFlatNoFourDimSide` from the smooth–smooth exclusion. -/
theorem regularTenFlat_no_four_dim_side_of [CharP F 2] [IsAlgClosed F]
    (hss : ∀ s₁ s₂ : RegularSide F, HodgePaired s₁ s₂ → s₁.SmoothSide → s₂.SmoothSide → False) :
    RegularTenFlatNoFourDimSide F := by
  intro d T h
  let P := regularTenFlatPairedData h
  have hfac := regularTenFlat_factors_ne_zero h
  have hxp : ∀ t, P.plusSide.x t ≠ 0 := fun t => (hfac t).1
  have hyp : ∀ t, P.plusSide.y t ≠ 0 := fun t => (hfac t).2.1
  have hxm : ∀ t, P.minusSide.x t ≠ 0 := fun t => (hfac t).2.2.1
  have hym : ∀ t, P.minusSide.y t ≠ 0 := fun t => (hfac t).2.2.2
  have hip := P.plusSide.dyad_linearIndependent hxp hyp
  have him := P.minusSide.dyad_linearIndependent hxm hym
  have hpm : HodgePaired P.plusSide P.minusSide :=
    hodgePaired_of_hodge (fun t => rfl) (fun v => zornAltMinus_eq_hodge v)
  have hmp : HodgePaired P.minusSide P.plusSide :=
    hodgePaired_of_hodge (fun t => rfl) (fun v => zornAltPlus_eq_hodge v)
  have hsqm : ¬ ∀ t, polarPart (P.minusSide.dyad t) = 0 := fun hsq =>
    RegularSide.square_pair_false P.minusSide P.plusSide (fun t => rfl)
      (fun v => zornAltPlus_eq_hodge v) him hip hxm hym hxp hyp hsq
  have hsqp : ¬ ∀ t, polarPart (P.plusSide.dyad t) = 0 := fun hsq =>
    RegularSide.square_pair_false P.plusSide P.minusSide (fun t => rfl)
      (fun v => zornAltMinus_eq_hodge v) hip him hxp hyp hxm hym hsq
  exact ⟨fun h4 hirr => four_dim_pair_false_of hss hpm hip him hxp hyp hxm hym h4 hirr hsqm,
    fun h4 hirr => four_dim_pair_false_of hss hmp him hip hxm hym hxp hyp h4 hirr hsqp⟩

end OctonionRank
