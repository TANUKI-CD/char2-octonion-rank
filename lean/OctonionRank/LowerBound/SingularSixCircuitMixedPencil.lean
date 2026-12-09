import OctonionRank.LowerBound.SingularSixCircuitMixedTranslate
import OctonionRank.LowerBound.QuarticConic

namespace OctonionRank

open Module
open scoped Classical

variable {F : Type*} [Field F] {r : ℕ}

/-- Output covectors annihilating a subspace under the coordinate pairing. -/
noncomputable def dotAnnihilator (U : Submodule F (Vec 8 F)) : Submodule F (Vec 8 F) :=
  (U.dualAnnihilator).comap (termCoordinateDual (F := F) (ι := Fin 8)).toLinearMap

theorem mem_dotAnnihilator (U : Submodule F (Vec 8 F)) (z : Vec 8 F) :
    z ∈ dotAnnihilator U ↔ ∀ v ∈ U, dot v z = 0 := by
  simp only [dotAnnihilator,Submodule.mem_comap,Submodule.mem_dualAnnihilator]
  constructor
  · intro h v hv
    have := h v hv
    change termCoordinateDual z v = 0 at this
    rw [term_coordinate_dual_eq_dot] at this
    change dot z v = 0 at this
    simpa [dot,mul_comm] using this
  · intro h v hv
    change termCoordinateDual z v = 0
    rw [term_coordinate_dual_eq_dot]
    change dot z v = 0
    simpa [dot,mul_comm] using h v hv

theorem finrank_dotAnnihilator (U : Submodule F (Vec 8 F)) :
    finrank F (dotAnnihilator U) + finrank F U = 8 := by
  have h := Subspace.finrank_add_finrank_dualAnnihilator_eq U
  have he : finrank F (dotAnnihilator U) = finrank F U.dualAnnihilator := by
    rw [dotAnnihilator,Submodule.comap_equiv_eq_map_symm,LinearEquiv.finrank_map_eq]
  rw [he,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at *
  omega

section Pencil

variable (d : Decomposition (zornTensor : Tensor 8 8 8 F) r)

/-- For local labels vanishing at a point, second inputs killed by the other local labels are
annihilated by that point. -/
theorem zorn_local_kernel_product_zero (J : Finset (Fin r)) (x : Fin 3 → F)
    (hvan : ∀ t ∈ J, dot (d.a t) ((canonicalSingularThree : Matrix (Fin 8) (Fin 3) F).mulVec x) = 0)
    (y : Vec 8 F) (hy : y ∈ labelKernel d.b (canonicalLocal d \ J)) :
    zorn ((canonicalSingularThree : Matrix (Fin 8) (Fin 3) F).mulVec x) y = 0 := by
  rw [← eval_zornTensor,d.eval_eq]
  funext o
  apply Finset.sum_eq_zero
  intro t _
  by_cases htJ : t ∈ J
  · rw [hvan t htJ]; ring
  · by_cases htL : t ∈ canonicalLocal d
    · rw [(mem_labelKernel _ _ _).mp hy t (Finset.mem_sdiff.mpr ⟨htL,htJ⟩)]; ring
    · have : dot (d.a t) ((canonicalSingularThree : Matrix (Fin 8) (Fin 3) F).mulVec x) = 0 := by
        by_contra hne
        exact htL ((mem_subspaceSupport _ _ _).mpr ⟨_,⟨x,rfl⟩,hne⟩)
      rw [this]; ring

/-- Same for output covectors. -/
theorem zorn_local_kernel_contraction_zero (J : Finset (Fin r)) (x : Fin 3 → F)
    (hvan : ∀ t ∈ J, dot (d.a t) ((canonicalSingularThree : Matrix (Fin 8) (Fin 3) F).mulVec x) = 0)
    (z : Vec 8 F) (hz : z ∈ labelKernel d.c (canonicalLocal d \ J)) (y : Vec 8 F) :
    dot (zorn ((canonicalSingularThree : Matrix (Fin 8) (Fin 3) F).mulVec x) y) z = 0 := by
  rw [zorn_dot_decomposition d]
  apply Finset.sum_eq_zero
  intro t _
  by_cases htJ : t ∈ J
  · rw [hvan t htJ]; ring
  · by_cases htL : t ∈ canonicalLocal d
    · rw [(mem_labelKernel _ _ _).mp hz t (Finset.mem_sdiff.mpr ⟨htL,htJ⟩)]; ring
    · have : dot (d.a t) ((canonicalSingularThree : Matrix (Fin 8) (Fin 3) F).mulVec x) = 0 := by
        by_contra hne
        exact htL ((mem_subspaceSupport _ _ _).mpr ⟨_,⟨x,rfl⟩,hne⟩)
      rw [this]; ring

theorem canonical_point_props (x : Fin 3 → F) (hx : x ≠ 0) :
    (canonicalSingularThree : Matrix (Fin 8) (Fin 3) F).mulVec x ≠ 0 ∧
      zornNorm ((canonicalSingularThree : Matrix (Fin 8) (Fin 3) F).mulVec x) = 0 := by
  rw [canonicalSingularThree_mulVec]
  refine ⟨fun h => hx ?_,by simp [zornNorm]⟩
  funext i
  fin_cases i
  · exact congrFun h 0
  · exact congrFun h 1
  · exact congrFun h 2

theorem minorIndependent_not_proportional {x₁ x₂ : Fin 3 → F} (hx : MinorIndependent x₁ x₂) (s : F) :
    (canonicalSingularThree : Matrix (Fin 8) (Fin 3) F).mulVec x₂ ≠
      s • (canonicalSingularThree : Matrix (Fin 8) (Fin 3) F).mulVec x₁ := by
  rw [canonicalSingularThree_mulVec,canonicalSingularThree_mulVec]
  intro h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp at h0 h1 h2
  rcases hx with hm | hm | hm <;> apply hm <;> simp only [h0,h1,h2] <;> ring

/-- Pencil bounds: at most two dimensions of second inputs and of output covectors survive the
other local labels when the labels vanish on a pencil of the canonical three-space. -/
theorem zorn_local_pencil_kernels [Infinite F] (J : Finset (Fin r)) {x₁ x₂ : Fin 3 → F}
    (hx : MinorIndependent x₁ x₂)
    (h₁ : ∀ t ∈ J, dot (d.a t) ((canonicalSingularThree : Matrix (Fin 8) (Fin 3) F).mulVec x₁) = 0)
    (h₂ : ∀ t ∈ J, dot (d.a t) ((canonicalSingularThree : Matrix (Fin 8) (Fin 3) F).mulVec x₂) = 0) :
    finrank F (labelKernel d.b (canonicalLocal d \ J)) ≤ 2 ∧
    (∀ y ∈ labelKernel d.b (canonicalLocal d \ J), y 1 = 0 ∧ y 2 = 0 ∧ y 3 = 0 ∧ y 7 = 0) ∧
    finrank F (labelKernel d.c (canonicalLocal d \ J)) ≤ 2 ∧
    (∀ z ∈ labelKernel d.c (canonicalLocal d \ J), z 0 = 0 ∧ z 1 = 0 ∧ z 2 = 0 ∧ z 6 = 0) := by
  let p := (canonicalSingularThree : Matrix (Fin 8) (Fin 3) F).mulVec x₁
  let q := (canonicalSingularThree : Matrix (Fin 8) (Fin 3) F).mulVec x₂
  obtain ⟨hp,hp0⟩ := canonical_point_props x₁ (minorIndependent_ne_zero hx)
  have hq0 : zornNorm q = 0 := by
    change zornNorm (canonicalSingularThree.mulVec x₂) = 0
    rw [canonicalSingularThree_mulVec]; simp [zornNorm]
  have hpq : zornPolar p q = 0 := by
    change zornPolar (canonicalSingularThree.mulVec x₁) (canonicalSingularThree.mulVec x₂) = 0
    rw [canonicalSingularThree_mulVec,canonicalSingularThree_mulVec]; simp [zornPolar]
  obtain ⟨hK,hI,_⟩ := zorn_null_pencil_geometry hp (minorIndependent_not_proportional hx) hp0 hq0 hpq
  refine ⟨?_,fun y hy => zorn_pencil_right_kernel_coordinates hx y
    (zorn_local_kernel_product_zero d J x₁ h₁ y hy) (zorn_local_kernel_product_zero d J x₂ h₂ y hy),?_,
    fun z hz => zorn_pencil_output_kernel_coordinates hx z
      (zorn_local_kernel_contraction_zero d J x₁ h₁ z hz) (zorn_local_kernel_contraction_zero d J x₂ h₂ z hz)⟩
  · rw [← hK]
    apply Submodule.finrank_mono
    intro y hy
    exact ⟨zorn_local_kernel_product_zero d J x₁ h₁ y hy,zorn_local_kernel_product_zero d J x₂ h₂ y hy⟩
  · have hle : labelKernel d.c (canonicalLocal d \ J) ≤ dotAnnihilator (zornPencilImage p q) := by
      intro z hz
      rw [mem_dotAnnihilator]
      intro v hv
      obtain ⟨a,⟨y1,rfl⟩,b,⟨y2,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hv
      have ha := zorn_local_kernel_contraction_zero d J x₁ h₁ z hz y1
      have hb := zorn_local_kernel_contraction_zero d J x₂ h₂ z hz y2
      change dot (zorn p y1 + zorn q y2) z = 0
      simp only [dot,Pi.add_apply,add_mul,Finset.sum_add_distrib] at ha hb ⊢
      rw [ha,hb,add_zero]
    have := Submodule.finrank_mono hle
    have h2 := finrank_dotAnnihilator (zornPencilImage p q)
    rw [hI] at h2
    omega

end Pencil

end OctonionRank
