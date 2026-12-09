import OctonionRank.LowerBound.CopyDiagonalObstruction

namespace OctonionRank

open Module

variable {F X : Type*} [Field F] [CharP F 2] [AddCommGroup X] [Module F X] [Module.Finite F X]

theorem alternating_off_blocks_of_isotropic_copy_planes
    (B : X →ₗ[F] X →ₗ[F] F) (hSym : ∀ v w, B v w = B w v)
    (hNondeg : ∀ v, (∀ w, B w v = 0) → v = 0)
    (U W : Submodule F X) (hUW : IsCompl U W) (hU : finrank F U = 2) (hW : finrank F W = 2)
    (hIU : ∀ u ∈ U, ∀ v ∈ U, B u v = 0) (hIW : ∀ u ∈ W, ∀ v ∈ W, B u v = 0) :
    ∃ N M : X →ₗ[F] X,
      (∀ x, B x (N x) = 0) ∧ (∀ x, B x (M x) = 0) ∧
      (∀ u ∈ U, N u = 0 ∧ M u ∈ W ∧ N (M u) = u) ∧
      (∀ w ∈ W, M w = 0 ∧ N w ∈ U ∧ M (N w) = w) := by
  let b := Module.finBasisOfFinrankEq F U hU
  let cross : W →ₗ[F] Vec 2 F := LinearMap.pi fun i => (B (b i)).comp W.subtype
  have hCross (w : W) (i : Fin 2) : cross w i = B (b i) w := rfl
  have hInj : Function.Injective cross := by
    apply LinearMap.ker_eq_bot.mp
    refine le_antisymm ?_ bot_le
    intro w hw
    apply (Submodule.mem_bot F).mpr
    apply Subtype.ext
    apply hNondeg
    intro x
    have hx : x ∈ U ⊔ W := hUW.sup_eq_top ▸ Submodule.mem_top
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
    have hUzero : (B.flip (w : X)).comp U.subtype = 0 := by
      apply b.ext
      intro i
      change cross w i = 0
      exact congrFun (show cross w = 0 from hw) i
    have hUzero' : B u w = 0 := LinearMap.congr_fun hUzero ⟨u,hu⟩
    rw [map_add B,LinearMap.add_apply,hUzero',hIW v hv _ w.2,zero_add]
  have hDim : finrank F W = finrank F (Vec 2 F) := by
    rw [hW,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  let eW := LinearEquiv.ofBijective cross
    ⟨hInj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hDim).mp hInj⟩
  let pair := LinearEquiv.finTwoArrow F F
  let swap := pair.trans ((LinearEquiv.prodComm F F F).trans pair.symm)
  let K : W ≃ₗ[F] U := eW.trans (swap.trans b.equivFun.symm)
  have hR (w : W) (i : Fin 2) : b.repr (K w) i = swap (cross w) i := by
    change b.equivFun (b.equivFun.symm (swap (cross w))) i = _
    rw [LinearEquiv.apply_symm_apply]
  have hK (w : W) : B (K w) w = 0 := by
    let eval : U →ₗ[F] F := (B.flip (w : X)).comp U.subtype
    have h := congrArg eval (b.sum_repr (K w))
    change eval (∑ i, b.repr (K w) i • b i) = eval (K w) at h
    rw [map_sum,Fin.sum_univ_two,map_smul,map_smul,hR,hR] at h
    change cross w 1 * cross w 0 + cross w 0 * cross w 1 = B (K w) w at h
    have hTwo : (2 : F) = 0 := CharP.cast_eq_zero F 2
    linear_combination -h + (cross w 0 * cross w 1) * hTwo
  let N := U.subtype.comp (K.toLinearMap.comp (W.projectionOnto U hUW.symm))
  let M := W.subtype.comp (K.symm.toLinearMap.comp (U.projectionOnto W hUW))
  have hNU (u : U) : N u = 0 := by
    change (K (W.projectionOnto U hUW.symm u) : X) = 0
    rw [W.projectionOnto_apply_of_mem_right hUW.symm u.2,map_zero]
    rfl
  have hMW (w : W) : M w = 0 := by
    change (K.symm (U.projectionOnto W hUW w) : X) = 0
    rw [U.projectionOnto_apply_of_mem_right hUW w.2,map_zero]
    rfl
  have hNW (w : W) : N w = K w := by
    change (K (W.projectionOnto U hUW.symm w) : X) = K w
    rw [W.projectionOnto_apply_left hUW.symm w]
  have hMU (u : U) : M u = K.symm u := by
    change (K.symm (U.projectionOnto W hUW u) : X) = K.symm u
    rw [U.projectionOnto_apply_left hUW u]
  have hNK (x : X) : B x (N x) = 0 := by
    have hx : x ∈ U ⊔ W := hUW.sup_eq_top ▸ Submodule.mem_top
    obtain ⟨a,ha,c,hc,rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add N,hNU ⟨a,ha⟩,hNW ⟨c,hc⟩,zero_add,map_add B,LinearMap.add_apply,
      hIU a ha _ (K ⟨c,hc⟩).2,zero_add,hSym]
    exact hK ⟨c,hc⟩
  have hMK (x : X) : B x (M x) = 0 := by
    have hx : x ∈ U ⊔ W := hUW.sup_eq_top ▸ Submodule.mem_top
    obtain ⟨a,ha,c,hc,rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add M,hMW ⟨c,hc⟩,hMU ⟨a,ha⟩,add_zero,map_add B,LinearMap.add_apply,
      hIW c hc _ (K.symm ⟨a,ha⟩).2,add_zero]
    have h := hK (K.symm ⟨a,ha⟩)
    rwa [LinearEquiv.apply_symm_apply] at h
  refine ⟨N,M,hNK,hMK,fun u hu => ⟨hNU ⟨u,hu⟩,?_,?_⟩,fun w hw => ⟨hMW ⟨w,hw⟩,?_,?_⟩⟩
  · rw [hMU ⟨u,hu⟩]
    exact (K.symm ⟨u,hu⟩).2
  · rw [hMU ⟨u,hu⟩,hNW,LinearEquiv.apply_symm_apply]
  · rw [hNW ⟨w,hw⟩]
    exact (K ⟨w,hw⟩).2
  · rw [hNW ⟨w,hw⟩,hMU,LinearEquiv.symm_apply_apply]

end OctonionRank
