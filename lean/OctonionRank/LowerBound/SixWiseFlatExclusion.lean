import OctonionRank.LowerBound.SixWiseFlatQualification

/-! Under six-wise independence, ten first coefficients that span six dimensions have a
two-dimensional annihilator supported on the other eight labels. It is not totally singular,
since `zorn_null_pencil_support_ge_nine` (in `EightLabelPencils`) would require nine labels, and
it is not tangent, since a tangent pair needs twelve labels. So it is polar-regular. -/

namespace OctonionRank

namespace SixWiseFlat

open Module

variable {F : Type*} [Field F] [CharP F 2] [IsAlgClosed F]

/-- Under six-wise independence, a ten-label six-dimensional first span has a polar-regular
annihilator. -/
theorem zorn_ten_flat_annihilator_regular (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (hS : ZornSixWise d) (T : Finset (Fin 18)) (hT : T.card = 10)
    (hr : finrank F (labelSpan (F := F) d.a T) = 6) :
    ZornPolarRegular (labelKernel d.a T) := by
  classical
  have hP : finrank F (labelKernel d.a T) = 2 := by
    have := labelKernel_finrank d.a T
    omega
  have hsupp : (subspaceSupport d.a (labelKernel d.a T)).card ≤ 8 := by
    have h := Finset.card_le_card (subspaceSupport_labelKernel_subset d.a T)
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      hT] at h
    exact h
  rcases zorn_two_space_trichotomy hP with hsing | ⟨u, hu, p, hp, hun, hp0, hpn, hup⟩ | hreg
  · exfalso
    have h9 := zorn_null_pencil_support_ge_nine d (labelKernel d.a T) hP hsing
      (fun x hx hq => by
        have h := fun h7 => zorn_sixWise_null_first_card d hS hx hq h7
        omega)
      (fun y hy hq => by
        have h := fun h7 => zorn_sixWise_null_second_card d hS hy hq h7
        omega)
      (fun z hz hq => by
        have h := fun h7 => zorn_sixWise_null_third_card d hS hz hq h7
        omega)
    omega
  · exfalso
    have := zorn_tangent_support_lower d (labelKernel d.a T) hu hp hun hp0 hpn hup
    omega
  · exact hreg

end SixWiseFlat

end OctonionRank
