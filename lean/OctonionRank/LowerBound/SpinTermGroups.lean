import OctonionRank.LowerBound.SpinBridge
import OctonionRank.Reductions.SliceSupport

namespace OctonionRank

open Module
open scoped BigOperators

variable {F : Type*} [Field F]

theorem spin_four_terms_resolving_bottom
    (b : Fin 4 → Dual F (Vec 4 F × Vec 4 F)) (c : Fin 4 → Vec 4 F × Vec 4 F)
    (h : ∀ u v : Vec 4 F, (∑ i, b i (u,v) • c i) = (0,v)) :
    ∃ e : Vec 4 F ≃ₗ[F] Vec 4 F,
      (∀ i, c i = (0,e (Pi.single i 1))) ∧
      ∀ i u v, b i (u,v) = e.symm v i := by
  let w := LinearEquiv.prodComm F (Vec 4 F) (Vec 4 F)
  let b' (i : Fin 4) := (b i).comp w.toLinearMap
  let c' (i : Fin 4) := w (c i)
  have h' (u v : Vec 4 F) : (∑ i, b' i (u,v) • c' i) = (u,0) := by
    have he := congrArg w (h v u)
    rw [map_sum] at he
    simp only [map_smul] at he
    exact he
  obtain ⟨e,he,hb⟩ := spin_four_terms_resolving_top b' c' h'
  refine ⟨e,fun i => ?_,fun i u v => hb i v u⟩
  have hc := congrArg w (he i)
  exact hc

theorem spinBasisScaling_eq_sum (e : Vec 4 F ≃ₗ[F] Vec 4 F) (δ u : Vec 4 F) :
    spinBasisScaling e δ u = ∑ i, (δ i * e.symm u i) • e (Pi.single i 1) := by
  classical
  have h : (fun i => δ i * e.symm u i) =
      ∑ j, (δ j * e.symm u j) • (Pi.single j 1 : Vec 4 F) := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply,smul_eq_mul,mul_ite]
  change e (fun i => δ i * e.symm u i) = _
  rw [h,map_sum]
  simp only [map_smul]


theorem spin_bridge_factor_of_term_sum [CharP F 2]
    (e f : Vec 4 F ≃ₗ[F] Vec 4 F) (α β : Vec 4 F)
    (b : Fin 4 → Dual F (Vec 4 F × Vec 4 F)) (c : Fin 4 → Vec 4 F × Vec 4 F)
    (h : ∀ u v : Vec 4 F, (spinBasisScaling e α u, spinBasisScaling f β v) +
        (∑ i, b i (u,v) • c i) = (v,u)) :
    ∃ D : Vec 4 F ≃ₗ[F] Vec 4 F,
      D.toLinearMap = spinBasisScaling e α ∧
      D.symm.toLinearMap = spinBasisScaling f β ∧
      ∀ u v, (∀ i, b i (u,v) = 0) ↔ v = D u := by
  let C := (Pi.basisFun F (Fin 4)).constr F c
  let P := (LinearMap.fst F (Vec 4 F) (Vec 4 F)).comp C
  let Q := (LinearMap.snd F (Vec 4 F) (Vec 4 F)).comp C
  let B := LinearMap.pi b
  let R := B.comp (LinearMap.inl F (Vec 4 F) (Vec 4 F))
  let S := B.comp (LinearMap.inr F (Vec 4 F) (Vec 4 F))
  have hRS (u v : Vec 4 F) : R u + S v = B (u,v) := by
    change B (u,0) + B (0,v) = B (u,v)
    rw [← map_add,Prod.mk_add_mk,add_zero,zero_add]
  have hCB (u v : Vec 4 F) : C (B (u,v)) = ∑ i, b i (u,v) • c i := by
    simp [C,B]
  have hEq (u v : Vec 4 F) :
      (spinBasisScaling e α u + P (R u + S v),
        spinBasisScaling f β v + Q (R u + S v)) = (v,u) := by
    rw [hRS]
    change (spinBasisScaling e α u, spinBasisScaling f β v) + C (B (u,v)) = (v,u)
    rw [hCB]
    exact h u v
  obtain ⟨D,hD,hInv,hGraph⟩ := spin_bridge_factorization e f α β P Q R S hEq
  refine ⟨D,hD,hInv,fun u v => ?_⟩
  rw [← hGraph,hRS]
  exact ⟨fun hw => funext hw,fun he i => congrFun he i⟩

theorem spin_term_sum_on_active
    {r : ℕ} (d : Decomposition (zornTensor : Tensor 8 8 8 F) r)
    (e f : (Vec 4 F × Vec 4 F) ≃ₗ[F] Vec 8 F) (x : Vec 8 F) (y : Vec 4 F × Vec 4 F)
    (A : Finset (Fin r)) (hA : activeLabels d x ⊆ A) :
    (∑ i : A, (dot (d.a i.1) x * dot (d.b i.1) (e y)) • f.symm (d.c i.1)) =
      f.symm (zorn x (e y)) := by
  classical
  have hEq : (∑ i : A, (dot (d.a i.1) x * dot (d.b i.1) (e y)) • f.symm (d.c i.1)) =
      f.symm (∑ i : A, (dot (d.a i.1) x * dot (d.b i.1) (e y)) • d.c i.1) := by
    simp only [map_sum,map_smul]
  rw [hEq]
  apply congrArg f.symm
  rw [← eval_zornTensor, d.eval_eq]
  funext o
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [Finset.sum_coe_sort A (fun i => dot (d.a i) x * dot (d.b i) (e y) * d.c i o)]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  have h : dot (d.a i) x = 0 := by
    by_contra hn
    exact hi (hA ((mem_activeLabels _ _ _).mpr hn))
  simp [h]

theorem spin_simple_bridge_eigenlines
    (D U V : Vec 4 F ≃ₗ[F] Vec 4 F) (α β : Vec 4 F)
    (hD : D.toLinearMap = spinBasisScaling U α) (hInv : D.symm.toLinearMap = spinBasisScaling V β)
    (hα : Function.Injective α) :
    ∃ j : Fin 4 → Fin 4, ∀ i,
      let u := U (Pi.single i 1)
      let v := D u
      u ≠ 0 ∧ v = α i • u ∧ (∀ k, k ≠ i → U.symm u k = 0) ∧
        (∀ k, k ≠ j i → V.symm v k = 0) := by
  classical
  have hEigen (i : Fin 4) : D (U (Pi.single i 1)) = α i • U (Pi.single i 1) := by
    change D.toLinearMap (U (Pi.single i 1)) = _
    rw [hD, spinBasisScaling_apply, ← map_smul]
    congr 1
    funext k
    by_cases hk : k = i
    · subst k
      rfl
    · simp [hk]
  have hU (i : Fin 4) : U (Pi.single i 1) ≠ 0 := by
    intro hz
    have he : (Pi.single i 1 : Vec 4 F) = 0 := U.injective (hz.trans (map_zero U).symm)
    have hh := congrFun he i
    simp at hh
  have ha0 (i : Fin 4) : α i ≠ 0 := by
    intro hz
    have hh := hEigen i
    rw [hz,zero_smul] at hh
    exact hU i (D.injective (hh.trans (map_zero D).symm))
  have hOne (i : Fin 4) : (Finset.univ.filter fun k => β k = (α i)⁻¹).card = 1 := by
    rw [← spin_inverse_eigenvalue_counts D U V α β hD hInv (α i) (ha0 i)]
    have he : (Finset.univ.filter fun k => α k = α i) = {i} := by
      ext k
      simp [hα.eq_iff]
    rw [he,Finset.card_singleton]
  choose j hj using fun i => Finset.card_eq_one.mp (hOne i)
  refine ⟨j,fun i => ⟨hU i,hEigen i,?_,?_⟩⟩
  · intro k hk
    rw [U.symm_apply_apply]
    simp [hk]
  · intro k hk
    let u := U (Pi.single i 1)
    let v := D u
    have hInv' : D.symm v = (α i)⁻¹ • v := by
      change D.symm (D u) = (α i)⁻¹ • D u
      rw [D.symm_apply_apply,hEigen,smul_smul,inv_mul_cancel₀ (ha0 i),one_smul]
    have hb : β k ≠ (α i)⁻¹ := by
      intro he
      have hm : k ∈ (Finset.univ.filter fun m => β m = (α i)⁻¹) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩
      rw [hj i] at hm
      exact hk (Finset.mem_singleton.mp hm)
    have hv' : spinBasisScaling V β v = (α i)⁻¹ • v := by
      change D.symm.toLinearMap v = _ at hInv'
      rwa [hInv] at hInv'
    rw [← V.apply_symm_apply v,spinBasisScaling_apply,← map_smul,V.injective.eq_iff] at hv'
    have he := congrFun hv' k
    change β k * V.symm v k = (α i)⁻¹ * V.symm v k at he
    have hp : (β k - (α i)⁻¹) * V.symm v k = 0 := by rw [sub_mul,he,sub_self]
    exact (mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr hb)

end OctonionRank
