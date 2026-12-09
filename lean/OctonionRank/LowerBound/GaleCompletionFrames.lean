import OctonionRank.LowerBound.GaleCompression
import OctonionRank.Core
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Pi

namespace OctonionRank

open Module

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [Module.Finite F V]

theorem gale_twelve_term_completion_frames
    (B : Vec 8 F →ₗ[F] V) (C : V →ₗ[F] Vec 8 F)
    (hB : Function.Injective B) (hC : Function.Surjective C) (hV : finrank F V = 12) :
    ∃ e f : (Vec 8 F × Vec 4 F) ≃ₗ[F] V,
      (∀ u, e (u,0) = B u) ∧ (∀ u v, C (f (u,v)) = u) := by
  have h8 : finrank F (Vec 8 F) = 8 := by
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  obtain ⟨K,hK⟩ := Submodule.exists_isCompl B.range
  have hBK := (Submodule.prodEquivOfIsCompl B.range K hK).finrank_eq
  rw [Module.finrank_prod,LinearMap.finrank_range_of_inj hB,h8,hV] at hBK
  have hK4 : finrank F K = 4 := by omega
  let eK := (Module.finBasisOfFinrankEq F K hK4).equivFun.symm
  let eB := LinearEquiv.ofInjective B hB
  let e := (eB.prodCongr eK).trans (Submodule.prodEquivOfIsCompl B.range K hK)
  obtain ⟨J,hJ⟩ := Submodule.exists_isCompl C.ker
  have hDim := C.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hC,finrank_top,h8,hV] at hDim
  have hC4 : finrank F C.ker = 4 := by omega
  let e₀ := (Module.finBasisOfFinrankEq F C.ker hC4).equivFun.symm
  let C₁ := C.domRestrict J
  have hC₁ : Function.Bijective C₁ := by
    constructor
    · apply LinearMap.ker_eq_bot.mp
      refine le_antisymm ?_ bot_le
      intro u hu
      have h : (u : V) ∈ C.ker ⊓ J := ⟨hu,u.2⟩
      rw [hJ.disjoint.eq_bot,Submodule.mem_bot] at h
      exact (Submodule.mem_bot F).mpr (Subtype.ext h)
    · intro u
      obtain ⟨v,hv⟩ := hC u
      have hh : v ∈ C.ker ⊔ J := hJ.sup_eq_top ▸ Submodule.mem_top
      obtain ⟨x,hx,y,hy,he⟩ := Submodule.mem_sup.mp hh
      refine ⟨⟨y,hy⟩,?_⟩
      change C y = u
      rw [← he,map_add,show C x = 0 from hx,zero_add] at hv
      exact hv
  let e₁ := (LinearEquiv.ofBijective C₁ hC₁).symm
  let f := (e₁.prodCongr e₀).trans (Submodule.prodEquivOfIsCompl J C.ker hJ.symm)
  refine ⟨e,f,fun u => ?_,fun u v => ?_⟩
  · change (eB u : V) + (eK 0 : V) = B u
    rw [map_zero]
    exact add_zero (B u)
  · change C ((e₁ u : V) + (e₀ v : V)) = u
    rw [map_add,show C (e₀ v) = 0 from (e₀ v).2,add_zero]
    exact (LinearEquiv.ofBijective C₁ hC₁).apply_symm_apply u

end OctonionRank
