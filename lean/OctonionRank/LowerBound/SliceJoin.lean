import OctonionRank.LowerBound.DyadIndependence
import OctonionRank.LowerBound.SmoothConicGale
import OctonionRank.LowerBound.UniformLower

namespace OctonionRank

open Module
open scoped BigOperators

variable {F : Type*} [Field F]

theorem finrank_slice_span_inf_coordinate_span
    {X V Y W : Type*} [AddCommGroup X] [Module F X]
    [AddCommGroup V] [Module F V] [AddCommGroup Y] [Module F Y] [AddCommGroup W] [Module F W]
    (B : X →ₗ[F] V) (C : V →ₗ[F] Y) (P : V →ₗ[F] W)
    (hB : Function.Injective B) (hC : Function.Injective C) :
    finrank F ↥((C.comp B).range ⊓ P.ker.map C) = finrank F (P.comp B).ker := by
  let T : Submodule F Y := (C.comp B).range ⊓ P.ker.map C
  let U := (P.comp B).ker
  let f : U →ₗ[F] T := ((C.comp B).domRestrict U).codRestrict T (fun x =>
    ⟨⟨x.1,rfl⟩,⟨B x.1,x.2,rfl⟩⟩)
  have hInj : Function.Injective f := by
    intro x y h
    exact Subtype.ext (hB (hC (congrArg Subtype.val h)))
  have hSurj : Function.Surjective f := by
    intro y
    obtain ⟨⟨x,hx⟩,⟨v,hv,he⟩⟩ := y.2
    have hxv : B x = v := hC (hx.trans he.symm)
    have hxU : x ∈ U := by
      change P (B x) = 0
      rw [hxv]
      exact hv
    exact ⟨⟨x,hxU⟩,Subtype.ext hx⟩
  exact (LinearEquiv.ofBijective f ⟨hInj,hSurj⟩).finrank_eq.symm

variable {m n k r : ℕ} {T : Tensor m n k F}

def firstTermEvaluation (d : Decomposition T r) : Vec m F →ₗ[F] Vec r F :=
  LinearMap.pi fun i => dotLinear (d.a i)

noncomputable def dyadSynthesis (d : Decomposition T r) :
    Vec r F →ₗ[F] (Fin n → Fin k → F) :=
  (Pi.basisFun F (Fin r)).constr F (coefficientDyad d)

theorem dyad_synthesis_injective (d : Decomposition T r) (hr : tensorRank T = r) :
    Function.Injective (dyadSynthesis d) := by
  rw [← LinearMap.ker_eq_bot]
  ext u
  rw [LinearMap.mem_ker,Submodule.mem_bot]
  constructor
  · intro h
    have he : ∑ i, u i • coefficientDyad d i = 0 := by simpa [dyadSynthesis] using h
    funext i
    exact Fintype.linearIndependent_iff.mp (coefficient_dyads_independent_of_minimal d hr) u he i
  · intro h
    rw [h,map_zero]

theorem first_evaluation_cut_kernel (d : Decomposition T r) (E : Finset (Fin r)) :
    ((termProjection (F := F) E).comp (firstTermEvaluation d)).ker = labelKernel d.a E := by
  ext u
  rw [mem_labelKernel,LinearMap.mem_ker]
  exact ⟨fun h i hi => congrFun h ⟨i,hi⟩,fun h => funext fun i => h i.1 i.2⟩

theorem zorn_first_term_evaluation_injective
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) :
    Function.Injective (firstTermEvaluation d) := by
  intro u v h
  have he (i : Fin 18) : dot (d.a i) u = dot (d.a i) v := congrFun h i
  have h' : zorn u zornOne = zorn v zornOne := by
    rw [← eval_zornTensor,← eval_zornTensor,d.eval_eq,d.eval_eq]
    simp [he]
  simpa only [zorn_one_right] using h'

theorem zorn_six_circuit_slice_join_dimensions [CharP F 2]
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (E : Finset (Fin 18))
    (hE : E.card = 6) (hRank : finrank F (labelSpan (F := F) d.a E) = 5) :
    let B := firstTermEvaluation d
    let C := dyadSynthesis d
    let P := termProjection (F := F) E
    let W : Submodule F (Fin 8 → Fin 8 → F) := (C.comp B).range
    let S : Submodule F (Fin 8 → Fin 8 → F) := P.ker.map C
    finrank F C.range = 18 ∧ finrank F W = 8 ∧ finrank F S = 12 ∧
      finrank F ↥(W ⊓ S) = 3 ∧ finrank F ↥(W ⊔ S) = 17 := by
  classical
  dsimp only
  let B := firstTermEvaluation d
  let C := dyadSynthesis d
  let P := termProjection (F := F) E
  let W : Submodule F (Fin 8 → Fin 8 → F) := (C.comp B).range
  let S : Submodule F (Fin 8 → Fin 8 → F) := P.ker.map C
  have hRankT : tensorRank (zornTensor : Tensor 8 8 8 F) = 18 :=
    le_antisymm (tensorRank_le d) rank_ge_18_characteristicTwo
  have hB := zorn_first_term_evaluation_injective d
  have hC := dyad_synthesis_injective d hRankT
  have hInf : finrank F ↥(W ⊓ S) = 3 := by
    have h := finrank_slice_span_inf_coordinate_span B C P hB hC
    change finrank F ↥(W ⊓ S) = finrank F
      (((termProjection (F := F) E).comp (firstTermEvaluation d)).ker) at h
    rw [first_evaluation_cut_kernel] at h
    have hK := labelKernel_finrank d.a E
    change finrank F ↥(W ⊓ S) = _ at h
    omega
  have hW : finrank F W = 8 := by
    have he : Function.Injective (C.comp B) := hC.comp hB
    change finrank F (C.comp B).range = 8
    rw [LinearMap.finrank_range_of_inj he,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  have hPS : Function.Surjective P := by
    intro u
    refine ⟨termEmbedding E u,?_⟩
    funext i
    change termEmbedding E u i.1 = u i
    rw [termEmbedding_apply,dite_eq_left i.2]
  have hK : finrank F P.ker = 12 := by
    have h := P.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hPS,finrank_top,
      Module.finrank_fintype_fun_eq_card,Fintype.card_coe,hE,
      Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at h
    omega
  have hS : finrank F S = 12 := (Submodule.equivMapOfInjective C hC P.ker).finrank_eq.symm.trans hK
  have hSup := Submodule.finrank_sup_add_finrank_inf_eq W S
  have hCR : finrank F C.range = 18 := by
    rw [LinearMap.finrank_range_of_inj hC,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  change finrank F C.range = 18 ∧ finrank F W = 8 ∧ finrank F S = 12 ∧
    finrank F ↥(W ⊓ S) = 3 ∧ finrank F ↥(W ⊔ S) = 17
  exact ⟨hCR,hW,hS,hInf,by omega⟩

end OctonionRank
