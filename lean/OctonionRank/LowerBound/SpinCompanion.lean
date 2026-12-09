import OctonionRank.LowerBound.SpinBridge
import OctonionRank.LowerBound.SmoothConicGale

namespace OctonionRank

open Module

variable {F : Type*} [Field F] [CharP F 2]

def spinCompanion (X Y : Vec 4 F →ₗ[F] Vec 4 F) :
    (Vec 4 F × Vec 4 F) →ₗ[F] (Vec 4 F × Vec 4 F) :=
  ((Y.comp (LinearMap.snd F _ _))).prod ((LinearMap.fst F _ _) + X.comp (LinearMap.snd F _ _))

omit [CharP F 2] in
theorem spinCompanion_apply (X Y : Vec 4 F →ₗ[F] Vec 4 F) (u v : Vec 4 F) :
    spinCompanion X Y (u,v) = (Y v,u + X v) := rfl

theorem spin_companion_eigenspace_finrank [DecidableEq F]
    (e : Vec 4 F ≃ₗ[F] Vec 4 F) (x y : Vec 4 F) (t : F) :
    finrank F (spinCompanion (spinBasisScaling e x) (spinBasisScaling e y) -
      t • LinearMap.id).ker = (Finset.univ.filter fun i => t ^ 2 + x i * t + y i = 0).card := by
  classical
  let X := spinBasisScaling e x
  let Y := spinBasisScaling e y
  let H := (spinCompanion X Y - t • LinearMap.id).ker
  let A := (Finset.univ : Finset (Fin 4)).filter fun i => t ^ 2 + x i * t + y i = 0
  let K := Pi.spanSubset F (A : Set (Fin 4))
  have hNeg (u : Vec 4 F) : -u = u := by
    have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
    funext i
    change -(u i) = u i
    exact (eq_neg_of_add_eq_zero_left (by rw [← two_mul,h2,zero_mul])).symm
  have hKer (u v : Vec 4 F) : (u,v) ∈ H ↔
      u = t • v + X v ∧ e.symm v ∈ K := by
    change (u,v) ∈ (spinCompanion X Y - t • LinearMap.id).ker ↔ _
    rw [LinearMap.mem_ker]
    change (Y v,u + X v) - (t • u,t • v) = 0 ↔ _
    rw [sub_eq_zero,Prod.mk_inj]
    have hFirst : u + X v = t • v ↔ u = t • v + X v := by
      rw [← eq_sub_iff_add_eq, sub_eq_add_neg,hNeg]
    rw [hFirst,and_comm]
    apply and_congr_right
    intro hu
    rw [hu,smul_add,smul_smul]
    let d := e.symm v
    have hv : e d = v := e.apply_symm_apply v
    have hX : X v = e (fun i => x i * d i) := by rw [← hv]; exact spinBasisScaling_apply e x d
    have hY : Y v = e (fun i => y i * d i) := by rw [← hv]; exact spinBasisScaling_apply e y d
    have hT : (t * t) • v = e ((t * t) • d) := by rw [map_smul,hv]
    rw [hX,hY,hT,← map_smul e t (fun i => x i * d i),
      ← map_add e ((t*t) • d) (t • fun i => x i * d i),e.injective.eq_iff,Pi.mem_spanSubset_iff]
    constructor
    · intro h i hi
      have hh := congrFun h i
      change y i * e.symm v i = (t*t) * e.symm v i + t * (x i * e.symm v i) at hh
      have hq : (t ^ 2 + x i * t + y i) * e.symm v i = 0 := by
        have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
        linear_combination -(hh) + y i * e.symm v i * h2
      exact (mul_eq_zero.mp hq).resolve_left (by simpa [A] using hi)
    · intro h
      funext i
      change y i * e.symm v i = (t*t) * e.symm v i + t * (x i * e.symm v i)
      by_cases hi : i ∈ A
      · have hq : t ^ 2 + x i * t + y i = 0 := (Finset.mem_filter.mp hi).2
        have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
        linear_combination e.symm v i * hq - ((t*t) * e.symm v i + t * (x i * e.symm v i)) * h2
      · have hz : e.symm v i = 0 := h i hi
        simp [hz]
  let g : H →ₗ[F] K := {
    toFun := fun w => ⟨e.symm w.1.2,((hKer w.1.1 w.1.2).mp w.2).2⟩
    map_add' := by
      intro a b
      apply Subtype.ext
      exact map_add e.symm a.1.2 b.1.2
    map_smul' := by
      intro c a
      apply Subtype.ext
      exact map_smul e.symm c a.1.2
  }
  have hg : Function.Bijective g := by
    constructor
    · intro a b h
      have he : a.1.2 = b.1.2 := e.symm.injective (congrArg Subtype.val h)
      apply Subtype.ext
      exact Prod.ext (((hKer a.1.1 a.1.2).mp a.2).1.trans
        (he ▸ ((hKer b.1.1 b.1.2).mp b.2).1.symm)) he
    · intro v
      let w := e v.1
      have hw : e.symm w ∈ K := by simp [w]
      refine ⟨⟨(t • w + X w,w),(hKer _ _).mpr ⟨rfl,hw⟩⟩,Subtype.ext ?_⟩
      exact e.symm_apply_apply v.1
  change finrank F H = A.card
  rw [(LinearEquiv.ofBijective g hg).finrank_eq]
  change finrank F (Pi.spanSubset F (A : Set (Fin 4))) = A.card
  rw [Pi.dim_spanSubset,Set.ncard_coe_finset]

def spinOneShortRadical (X : Vec 4 F →ₗ[F] Vec 4 F) :
    (Vec 4 F × Vec 4 F) ≃ₗ[F] (Vec 4 F × Vec 4 F) where
  toFun w := (X w.1 + w.2,w.1)
  invFun w := (w.2,w.1 + X w.2)
  left_inv w := by
    refine Prod.ext ?_ ?_
    · rfl
    change X w.1 + w.2 + X w.1 = w.2
    rw [add_comm (X w.1) w.2,add_assoc,← two_smul F (X w.1)]
    have hTwo : (2 : F) = 0 := CharP.cast_eq_zero F 2
    rw [hTwo,zero_smul,add_zero]
  right_inv w := by
    refine Prod.ext ?_ rfl
    change X w.2 + (w.1 + X w.2) = w.1
    rw [add_comm w.1 (X w.2),← add_assoc,← two_smul F (X w.2)]
    have hTwo : (2 : F) = 0 := CharP.cast_eq_zero F 2
    rw [hTwo,zero_smul,zero_add]
  map_add' a b := by
    refine Prod.ext ?_ rfl
    change X (a.1+b.1) + (a.2+b.2) = (X a.1+a.2)+(X b.1+b.2)
    rw [map_add,add_add_add_comm]
  map_smul' s a := by
    refine Prod.ext ?_ rfl
    change X (s • a.1) + s • a.2 = s • (X a.1 + a.2)
    rw [map_smul,smul_add]

omit [CharP F 2] in
def spinOneShortOpposite (Y : Vec 4 F →ₗ[F] Vec 4 F) :
    (Vec 4 F × Vec 4 F) →ₗ[F] (Vec 4 F × Vec 4 F) :=
  (Y.comp (LinearMap.fst F _ _)).prod (LinearMap.snd F _ _)

theorem spin_one_short_companion_conjugate_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hι : Fintype.card ι = 8) (X Y : Vec 4 F →ₗ[F] Vec 4 F)
    (B : (Vec 4 F × Vec 4 F) →ₗ[F] (ι → F)) (C : (ι → F) →ₗ[F] (Vec 4 F × Vec 4 F))
    (r t : ι → F)
    (hH : C.comp ((termDiagonal r).comp B) = (spinOneShortRadical X).toLinearMap)
    (hM : C.comp ((termDiagonal t).comp B) = spinOneShortOpposite Y) :
    ∃ e : (ι → F) ≃ₗ[F] (Vec 4 F × Vec 4 F), e.toLinearMap = C ∧
      (∀ i, r i ≠ 0) ∧
      ∀ x, spinCompanion X Y (e x) = e (fun i => (t i / r i) * x i) := by
  let H := spinOneShortRadical X
  have hDim : finrank F (ι → F) = finrank F (Vec 4 F × Vec 4 F) := by
    rw [Module.finrank_fintype_fun_eq_card,hι,finrank_prod]
    simp [Module.finrank_fintype_fun_eq_card]
  have hH' (x : Vec 4 F × Vec 4 F) : C (termDiagonal r (B x)) = H x :=
    LinearMap.congr_fun hH x
  have hSurj : Function.Surjective C := by
    intro v
    have he := hH' (H.symm v)
    exact ⟨termDiagonal r (B (H.symm v)),he.trans (H.apply_symm_apply v)⟩
  have hInj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hDim).mpr hSurj
  let e := LinearEquiv.ofBijective C ⟨hInj,hSurj⟩
  have hDiag (w : ι → F) : termDiagonal r (B (H.symm (e w))) = w := by
    apply hInj
    exact (hH' _).trans (H.apply_symm_apply (e w))
  have hr (i : ι) : r i ≠ 0 := by
    intro h
    have he := congrFun (hDiag (Pi.single i 1)) i
    change r i * B (H.symm (e (Pi.single i 1))) i = _ at he
    simp [h] at he
  refine ⟨e,rfl,hr,fun w => ?_⟩
  have hM' : C (termDiagonal t (B (H.symm (e w)))) = spinOneShortOpposite Y (H.symm (e w)) :=
    LinearMap.congr_fun hM _
  have he : spinOneShortOpposite Y (H.symm (e w)) = spinCompanion X Y (e w) := rfl
  rw [← he,← hM']
  change C _ = C _
  congr 1
  funext i
  have h := congrFun (hDiag w) i
  change r i * B (H.symm (e w)) i = w i at h
  change t i * B (H.symm (e w)) i = (t i / r i) * w i
  rw [← h,← mul_assoc,div_mul_cancel₀ _ (hr i)]

omit [CharP F 2] in
theorem finrank_eigenspace_of_conjugate_diagonal {ι W : Type*} [Fintype ι] [DecidableEq F]
    [AddCommGroup W] [Module F W]
    (e : (ι → F) ≃ₗ[F] W) (D : W →ₗ[F] W) (a : ι → F)
    (hD : ∀ w, D (e w) = e (fun i => a i * w i)) (t : F) :
    finrank F (D - t • LinearMap.id).ker = (Finset.univ.filter fun i => a i = t).card := by
  let A := Finset.univ.filter fun i => a i = t
  let U := Pi.spanSubset F (A : Set ι)
  have hMap : U.map e.toLinearMap = (D - t • LinearMap.id).ker := by
    ext y
    obtain ⟨x,rfl⟩ := e.surjective y
    have hx : e x ∈ U.map e.toLinearMap ↔ x ∈ U := by
      constructor
      · rintro ⟨v,hv,he⟩
        exact e.injective he ▸ hv
      · exact fun h => ⟨x,h,rfl⟩
    rw [hx,LinearMap.mem_ker]
    change x ∈ Pi.spanSubset F (A : Set ι) ↔ D (e x) - t • e x = 0
    rw [sub_eq_zero,hD,← map_smul,e.injective.eq_iff,Pi.mem_spanSubset_iff]
    constructor
    · intro h
      funext i
      by_cases hi : a i = t
      · simp [hi]
      · have he := h i (by simp [A,hi])
        simp [he]
    · intro h i hi
      have ht : a i ≠ t := by simpa [A] using hi
      have hmul : (a i - t) * x i = 0 := by
        rw [sub_mul,sub_eq_zero]
        exact congrFun h i
      exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr ht)
  rw [← hMap,← (Submodule.equivMapOfInjective e.toLinearMap e.injective U).finrank_eq]
  change finrank F (Pi.spanSubset F (A : Set ι)) = A.card
  rw [Pi.dim_spanSubset,Set.ncard_coe_finset]

end OctonionRank
