import OctonionRank.LowerBound.SingularSixCircuitGaleOctonion
import OctonionRank.LowerBound.SingularSixCircuitPoleBound

namespace OctonionRank

open Module MvPolynomial
open scoped Classical

universe u

variable {F : Type u} [Field F]

section Loss

variable {ι τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ]

/-- Vectors of a kernel supported on a label set correspond to the kernel of the restricted matrix. -/
theorem finrank_ker_inf_supported (G : Matrix τ ι F) (J : Finset ι) :
    finrank F (LinearMap.ker G.mulVecLin ⊓ labelSupported J : Submodule F (ι → F)) =
      finrank F (LinearMap.ker (Matrix.submatrix G id (fun i : J => i.1)).mulVecLin) := by
  let ext : (J → F) →ₗ[F] (ι → F) :=
    { toFun := fun u i => if h : i ∈ J then u ⟨i,h⟩ else 0
      map_add' := fun u v => by funext i; by_cases h : i ∈ J <;> simp [h]
      map_smul' := fun c u => by funext i; by_cases h : i ∈ J <;> simp [h] }
  have hmul (u : J → F) : G.mulVec (ext u) = (Matrix.submatrix G id (fun i : J => i.1)).mulVec u := by
    funext t
    simp only [Matrix.mulVec,dotProduct,Matrix.submatrix_apply,id]
    rw [← Finset.sum_subset (Finset.subset_univ J)]
    · rw [← Finset.sum_coe_sort]
      apply Finset.sum_congr rfl
      intro i _
      simp [ext,i.2]
    · intro i _ hi; simp [ext,hi]
  let φ : LinearMap.ker (Matrix.submatrix G id (fun i : J => i.1)).mulVecLin →ₗ[F]
      (LinearMap.ker G.mulVecLin ⊓ labelSupported J : Submodule F (ι → F)) :=
    { toFun := fun u => ⟨ext u.1,by
          refine ⟨?_,fun i hi => by simp [ext,hi]⟩
          change G.mulVec (ext u.1) = 0
          rw [hmul]; exact u.2⟩
      map_add' := fun u v => by ext i; simp
      map_smul' := fun c u => by ext i; simp }
  have hφ : Function.Bijective φ := by
    constructor
    · intro u v h
      apply Subtype.ext
      funext i
      have := congrFun (congrArg Subtype.val h) i.1
      simpa [φ,ext,i.2] using this
    · rintro ⟨w,hw1,hw2⟩
      let u : J → F := fun i => w i.1
      have hu : ext u = w := by
        funext i
        by_cases h : i ∈ J
        · simp [ext,u,h]
        · simp [ext,h,hw2 i h]
      refine ⟨⟨u,?_⟩,Subtype.ext hu⟩
      change (Matrix.submatrix G id (fun i : J => i.1)).mulVec u = 0
      rw [← hmul,hu]; exact hw1
  exact ((LinearEquiv.ofBijective φ hφ).finrank_eq).symm

/-- Scaling coordinates by nonzero constants preserves supported dimensions. -/
theorem finrank_map_diagonal_inf_supported (s : ι → F) (hs : ∀ i, s i ≠ 0)
    (R : Submodule F (ι → F)) (J : Finset ι) :
    finrank F (R.map (termDiagonalEquiv s hs).toLinearMap ⊓ labelSupported J : Submodule F (ι → F)) =
      finrank F (R ⊓ labelSupported J : Submodule F (ι → F)) := by
  have hEq : (R.map (termDiagonalEquiv s hs).toLinearMap ⊓ labelSupported J : Submodule F (ι → F)) =
      (R ⊓ labelSupported J).map (termDiagonalEquiv s hs).toLinearMap := by
    ext w
    simp only [Submodule.mem_inf,Submodule.mem_map]
    constructor
    · rintro ⟨⟨v,hv,rfl⟩,hw⟩
      refine ⟨v,⟨hv,fun i hi => ?_⟩,rfl⟩
      have := hw i hi
      change s i * v i = 0 at this
      exact (mul_eq_zero.mp this).resolve_left (hs i)
    · rintro ⟨v,⟨hv,hs'⟩,rfl⟩
      refine ⟨⟨v,hv,rfl⟩,fun i hi => ?_⟩
      change s i * v i = 0
      rw [hs' i hi,mul_zero]
  rw [hEq,LinearEquiv.finrank_map_eq]

end Loss

section Groups

variable {ι : Type} [Fintype ι] [DecidableEq ι] {α : ι → (Fin 3 → F) →ₗ[F] F} (FG : FormGrouping α)

theorem formGroup_eq_labelGroup (i : ι) : formGroup α i = labelGroup FG.g (FG.g i) := by
  ext i'
  simp only [formGroup,labelGroup,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨s,hs⟩
    by_contra hne
    rw [FG.eq i',FG.eq i,smul_smul] at hs
    apply FG.sep _ _ hne ((FG.scale i')⁻¹ * (s * FG.scale i))
    rw [mul_smul,← hs,smul_smul,inv_mul_cancel₀ (FG.scale_ne i'),one_smul]
  · intro h
    refine ⟨FG.scale i' * (FG.scale i)⁻¹,?_⟩
    rw [FG.eq i',FG.eq i,h,smul_smul,mul_assoc,inv_mul_cancel₀ (FG.scale_ne i),mul_one]

theorem labelGroup_injective_of_grouping : Function.Injective (labelGroup FG.g) := by
  intro j j' h
  obtain ⟨i,rfl⟩ := FG.surj j
  have hi : i ∈ labelGroup FG.g (FG.g i) := by simp [labelGroup]
  rw [h] at hi
  exact (Finset.mem_filter.mp hi).2

theorem formGroups_eq_image : formGroups α = Finset.univ.image (labelGroup FG.g) := by
  ext J
  simp only [formGroups,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨FG.g i,(formGroup_eq_labelGroup FG i).symm⟩
  · rintro ⟨j,rfl⟩
    obtain ⟨i,rfl⟩ := FG.surj j
    exact ⟨i,formGroup_eq_labelGroup FG i⟩

theorem sum_formGroups (φ : Finset ι → ℕ) :
    ∑ J ∈ formGroups α, φ J = ∑ j : FG.κ, φ (labelGroup FG.g j) := by
  rw [formGroups_eq_image FG,Finset.sum_image (fun j _ j' _ h => labelGroup_injective_of_grouping FG h)]

theorem card_filter_formGroups (P : Finset ι → Prop) :
    ((formGroups α).filter P).card = (Finset.univ.filter (fun j : FG.κ => P (labelGroup FG.g j))).card := by
  rw [formGroups_eq_image FG,Finset.filter_image,Finset.card_image_of_injective _
    (labelGroup_injective_of_grouping FG)]

theorem group_vanish_iff (j : FG.κ) (x : Fin 3 → F) :
    (∀ i ∈ labelGroup FG.g j, α i x = 0) ↔ FG.form j x = 0 := by
  obtain ⟨i0,rfl⟩ := FG.surj j
  constructor
  · intro h
    have := h i0 (by simp [labelGroup])
    rw [FG.eq i0,LinearMap.smul_apply,smul_eq_mul] at this
    exact (mul_eq_zero.mp this).resolve_left (FG.scale_ne i0)
  · intro h i hi
    have hg : FG.g i = FG.g i0 := (Finset.mem_filter.mp hi).2
    rw [FG.eq i,LinearMap.smul_apply,hg,h,smul_zero]

end Groups

end OctonionRank
