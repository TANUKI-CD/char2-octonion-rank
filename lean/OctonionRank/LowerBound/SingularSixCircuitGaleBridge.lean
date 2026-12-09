import OctonionRank.LowerBound.SingularSixCircuitGaleCharges
import OctonionRank.LowerBound.SingularSixCircuitTransposeKernel
import OctonionRank.LowerBound.SingularThreeGaleConciseness
import OctonionRank.LowerBound.LinearPolynomialPrime

namespace OctonionRank

open Module MvPolynomial
open scoped Classical

universe u

variable {F : Type u} [Field F]

/-- The polynomial of a linear form on `F³`. -/
noncomputable def formPolynomial (l : (Fin 3 → F) →ₗ[F] F) : homogeneousSubmodule (Fin 3) F 1 :=
  ⟨linearHomogeneousPolynomial (fun k => l (Pi.single k 1)),
    linear_homogeneous_polynomial_homogeneous _⟩

theorem formPolynomial_eval (l : (Fin 3 → F) →ₗ[F] F) (x : Fin 3 → F) :
    MvPolynomial.eval x (formPolynomial l).1 = l x := by
  rw [formPolynomial,linear_homogeneous_polynomial_eval]
  have hx : x = ∑ k, x k • (Pi.single k 1 : Fin 3 → F) := by
    funext i; simp [Finset.sum_apply,Pi.single_apply]
  have : l x = ∑ k, x k * l (Pi.single k 1) := by
    conv_lhs => rw [hx]
    rw [map_sum]
    simp only [map_smul,smul_eq_mul]
  rw [this]
  exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)

theorem formPolynomial_prime {l : (Fin 3 → F) →ₗ[F] F} (hl : l ≠ 0) : Prime (formPolynomial l).1 := by
  have : ∃ k, l (Pi.single k 1) ≠ 0 := by
    by_contra h
    push Not at h
    apply hl
    apply LinearMap.ext
    intro x
    have hx : x = ∑ k, x k • (Pi.single k 1 : Fin 3 → F) := by
      funext i; simp [Finset.sum_apply,Pi.single_apply]
    conv_lhs => rw [hx]
    rw [map_sum]
    simp only [map_smul,h,smul_zero,Finset.sum_const_zero,LinearMap.zero_apply]
  obtain ⟨k,hk⟩ := this
  show Prime (linearHomogeneousPolynomial (fun k => l (Pi.single k 1)))
  exact linear_homogeneous_polynomial_prime (σ := Fin 3) _ k hk

theorem formPolynomial_not_dvd {l m : (Fin 3 → F) →ₗ[F] F} (v : Fin 3 → F) (hl : l v = 0)
    (hm : m v ≠ 0) : ¬ (formPolynomial l).1 ∣ (formPolynomial m).1 := by
  have h1 := (formPolynomial_eval l v).trans hl
  have h2 : MvPolynomial.eval v (formPolynomial m).1 ≠ 0 := by rw [formPolynomial_eval]; exact hm
  change MvPolynomial.eval v (linearHomogeneousPolynomial (fun k => l (Pi.single k 1))) = 0 at h1
  change MvPolynomial.eval v (linearHomogeneousPolynomial (fun k => m (Pi.single k 1))) ≠ 0 at h2
  rw [linear_homogeneous_polynomial_eval] at h1 h2
  show ¬ linearHomogeneousPolynomial (fun k => l (Pi.single k 1)) ∣
    linearHomogeneousPolynomial (fun k => m (Pi.single k 1))
  exact linear_polynomial_nondivisibility_of_separating_evaluation (σ := Fin 3) _ _ v h1 h2

/-- Normalized groups of proportional nonzero linear forms. -/
structure FormGrouping {ι : Type*} [Fintype ι] (α : ι → (Fin 3 → F) →ₗ[F] F) where
  κ : Type u
  fκ : Fintype κ
  dκ : DecidableEq κ
  g : ι → κ
  form : κ → (Fin 3 → F) →ₗ[F] F
  scale : ι → F
  scale_ne : ∀ i, scale i ≠ 0
  eq : ∀ i, α i = scale i • form (g i)
  form_ne : ∀ j, form j ≠ 0
  sep : ∀ i j, i ≠ j → ∀ s : F, form i ≠ s • form j
  surj : Function.Surjective g

theorem exists_formGrouping [Infinite F] {ι : Type} [Fintype ι] (α : ι → (Fin 3 → F) →ₗ[F] F)
    (hα : ∀ i, α i ≠ 0) : Nonempty (FormGrouping α) := by
  obtain ⟨v,hv⟩ := finite_nonzero_forms_avoid_zeros α Finset.univ (fun i _ => hα i)
  let s (i : ι) := α i v
  have hs (i : ι) : s i ≠ 0 := hv i (Finset.mem_univ i)
  let n (i : ι) : (Fin 3 → F) →ₗ[F] F := (s i)⁻¹ • α i
  let K := (Finset.univ : Finset ι).image n
  have hNorm (i : ι) : n i v = 1 := by
    change (s i)⁻¹ * s i = 1
    exact inv_mul_cancel₀ (hs i)
  have hNorm' (j : K) : j.1 v = 1 := by
    obtain ⟨i,_,h⟩ := Finset.mem_image.mp j.2
    rw [← h,hNorm]
  refine ⟨⟨K,inferInstance,inferInstance,fun i => ⟨n i,Finset.mem_image_of_mem n (Finset.mem_univ i)⟩,
    fun j => j.1,s,hs,fun i => ?_,fun j h => ?_,fun i j hij t h => ?_,fun j => ?_⟩⟩
  · change α i = s i • ((s i)⁻¹ • α i)
    rw [smul_smul,mul_inv_cancel₀ (hs i),one_smul]
  · have := hNorm' j
    rw [h] at this
    exact one_ne_zero (this.symm.trans (LinearMap.zero_apply v))
  · have he := LinearMap.congr_fun h v
    rw [LinearMap.smul_apply,hNorm',hNorm',smul_eq_mul,mul_one] at he
    rw [← he,one_smul] at h
    exact hij (Subtype.ext h)
  · obtain ⟨i,_,h⟩ := Finset.mem_image.mp j.2
    exact ⟨i,Subtype.ext h⟩

section MatrixBases

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- A matrix whose columns are a basis of the kernel of `A`. -/
theorem exists_kernel_basis_matrix (A : Matrix m n F) :
    ∃ (p : ℕ) (Z : Matrix n (Fin p) F), Function.Injective Z.mulVecLin ∧
      LinearMap.range Z.mulVecLin = LinearMap.ker A.mulVecLin ∧
      p = finrank F (LinearMap.ker A.mulVecLin) := by
  let K := LinearMap.ker A.mulVecLin
  let b := Module.finBasis F K
  let Z : Matrix n (Fin (finrank F K)) F := Matrix.of fun i j => (b j : n → F) i
  have hZ (v : Fin (finrank F K) → F) : Z.mulVec v = ((∑ j, v j • b j : K) : n → F) := by
    funext i
    simp [Z,Matrix.mulVec,dotProduct,Finset.sum_apply,mul_comm]
  refine ⟨finrank F K,Z,?_,?_,rfl⟩
  · intro v w h
    change Z.mulVec v = Z.mulVec w at h
    rw [hZ,hZ] at h
    have h' := Subtype.ext h
    have := b.linearIndependent
    rw [Fintype.linearIndependent_iff] at this
    funext j
    have := this (v - w) (by
      simp only [Pi.sub_apply,sub_smul,Finset.sum_sub_distrib]
      rw [h',sub_self])
    exact sub_eq_zero.mp (this j)
  · apply le_antisymm
    · rintro _ ⟨v,rfl⟩
      change Z.mulVec v ∈ K
      rw [hZ]; exact Submodule.coe_mem _
    · intro x hx
      obtain ⟨v,hv⟩ : ∃ v : Fin (finrank F K) → F, ∑ j, v j • b j = (⟨x,hx⟩ : K) := by
        refine ⟨b.repr ⟨x,hx⟩,?_⟩
        exact b.sum_repr _
      refine ⟨v,?_⟩
      change Z.mulVec v = x
      rw [hZ,hv]

/-- If the columns of `Z` are a basis of `ker A`, then `ker Zᵀ` is the range of `Aᵀ`. -/
theorem ker_transpose_kernel_basis (A : Matrix m n F) {p : ℕ} (Z : Matrix n (Fin p) F)
    (hZi : Function.Injective Z.mulVecLin) (hZ : LinearMap.range Z.mulVecLin = LinearMap.ker A.mulVecLin) :
    LinearMap.ker (Matrix.transpose Z).mulVecLin = LinearMap.range (Matrix.transpose A).mulVecLin := by
  classical
  have hAZ : A * Z = 0 := by
    ext i j
    have : Z.mulVec (Pi.single j 1) ∈ LinearMap.ker A.mulVecLin := by rw [← hZ]; exact ⟨_,rfl⟩
    have h := congrFun (show A.mulVec (Z.mulVec (Pi.single j 1)) = 0 from this) i
    rw [Matrix.mul_apply]
    simpa [Matrix.mulVec,dotProduct,Pi.single_apply] using h
  have hle : LinearMap.range (Matrix.transpose A).mulVecLin ≤ LinearMap.ker (Matrix.transpose Z).mulVecLin := by
    rintro _ ⟨v,rfl⟩
    change (Matrix.transpose Z).mulVec ((Matrix.transpose A).mulVec v) = 0
    rw [Matrix.mulVec_mulVec,← Matrix.transpose_mul,hAZ,Matrix.transpose_zero,Matrix.zero_mulVec]
  apply (Submodule.eq_of_le_of_finrank_le hle _).symm
  have h1 := (Matrix.transpose Z).mulVecLin.finrank_range_add_finrank_ker
  have h2 := A.mulVecLin.finrank_range_add_finrank_ker
  have hrZ : finrank F (LinearMap.range (Matrix.transpose Z).mulVecLin) = p := by
    have := Matrix.rank_transpose Z
    rw [Matrix.rank,Matrix.rank,LinearMap.finrank_range_of_inj hZi,Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin] at this
    exact this
  have hrA : finrank F (LinearMap.range (Matrix.transpose A).mulVecLin) =
      finrank F (LinearMap.range A.mulVecLin) := Matrix.rank_transpose A
  have hkA : finrank F (LinearMap.ker A.mulVecLin) = p := by
    rw [← hZ,LinearMap.finrank_range_of_inj hZi,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  rw [Module.finrank_fintype_fun_eq_card] at h1 h2
  omega

end MatrixBases

end OctonionRank
