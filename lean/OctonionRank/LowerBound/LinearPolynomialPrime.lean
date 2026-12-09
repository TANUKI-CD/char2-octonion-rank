import OctonionRank.LowerBound.HomogeneousPolynomialDimensions
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Prime.Lemmas

namespace OctonionRank

open MvPolynomial
open scoped Classical

variable {F σ : Type*} [Field F] [Fintype σ] [DecidableEq σ]

noncomputable def linearHomogeneousPolynomial (a : σ → F) : MvPolynomial σ F :=
  ∑ i, C (a i) * X i

omit [DecidableEq σ] in
theorem linear_homogeneous_polynomial_eval (a x : σ → F) :
    MvPolynomial.eval x (linearHomogeneousPolynomial a) = ∑ i, a i * x i := by
  simp [linearHomogeneousPolynomial]

omit [DecidableEq σ] in
theorem linear_homogeneous_polynomial_homogeneous (a : σ → F) :
    (linearHomogeneousPolynomial a).IsHomogeneous 1 := by
  apply (homogeneousSubmodule σ F 1).sum_mem
  intro i _
  exact (isHomogeneous_X F i).C_mul (a i)

theorem linear_homogeneous_polynomial_prime (a : σ → F) (i : σ) (ha : a i ≠ 0) :
    Prime (linearHomogeneousPolynomial a) := by
  let L := linearHomogeneousPolynomial a
  let R : MvPolynomial σ F := ∑ j ∈ Finset.univ.erase i, C (a j) * X j
  have hL : L = C (a i) * X i + R := by
    have h := Finset.sum_erase_add Finset.univ (fun j => C (a j) * X j) (Finset.mem_univ i)
    change R + C (a i) * X i = L at h
    exact h.symm.trans (add_comm _ _)
  let A : MvPolynomial σ F := C (a i)⁻¹ * (X i - R)
  let φ : MvPolynomial σ F →ₐ[F] MvPolynomial σ F := aeval (fun j => if j = i then L else X j)
  let ψ : MvPolynomial σ F →ₐ[F] MvPolynomial σ F := aeval (fun j => if j = i then A else X j)
  have hφR : φ R = R := by
    change φ (∑ j ∈ Finset.univ.erase i, C (a j) * X j) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := (Finset.mem_erase.mp hj).1
    simp [φ,hj']
  have hψR : ψ R = R := by
    change ψ (∑ j ∈ Finset.univ.erase i, C (a j) * X j) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := (Finset.mem_erase.mp hj).1
    simp [ψ,hj']
  have hφX : φ (X i) = L := by simp [φ]
  have hψX : ψ (X i) = A := by simp [ψ]
  have hφA : φ A = X i := by
    change φ (C (a i)⁻¹ * (X i - R)) = X i
    rw [map_mul,map_sub,hφX,hφR,hL,add_sub_cancel_right]
    have hC : φ (C (a i)⁻¹) = C (a i)⁻¹ := by simp [φ]
    rw [hC,← mul_assoc,← map_mul,inv_mul_cancel₀ ha,map_one,one_mul]
  have hψL : ψ L = X i := by
    rw [hL,map_add,map_mul,hψX,hψR]
    have hC : ψ (C (a i)) = C (a i) := by simp [ψ]
    change ψ (C (a i)) * (C (a i)⁻¹ * (X i - R)) + R = X i
    rw [hC,← mul_assoc,← map_mul,mul_inv_cancel₀ ha,map_one,one_mul,sub_add_cancel]
  have hφψ : φ.comp ψ = AlgHom.id F (MvPolynomial σ F) := by
    apply MvPolynomial.algHom_ext
    intro j
    by_cases hj : j = i
    · subst j
      exact (congrArg φ hψX).trans hφA
    · change φ (ψ (X j)) = X j
      simp [φ,ψ,hj]
  have hψφ : ψ.comp φ = AlgHom.id F (MvPolynomial σ F) := by
    apply MvPolynomial.algHom_ext
    intro j
    by_cases hj : j = i
    · subst j
      exact (congrArg ψ hφX).trans hψL
    · change ψ (φ (X j)) = X j
      simp [φ,ψ,hj]
  let e := AlgEquiv.ofAlgHom φ ψ hφψ hψφ
  have he : Prime (e (X i)) := (MulEquiv.prime_iff e).mpr (X_prime (R := F) (i := i))
  change Prime (φ (X i)) at he
  change Prime L
  rwa [← hφX]

omit [DecidableEq σ] in
theorem linear_polynomial_nondivisibility_of_separating_evaluation (a b v : σ → F)
    (hv : (∑ i, a i * v i) = 0) (hb : (∑ i, b i * v i) ≠ 0) :
    ¬ linearHomogeneousPolynomial a ∣ linearHomogeneousPolynomial b := by
  rintro ⟨p,hp⟩
  have h := congrArg (MvPolynomial.eval v) hp
  rw [map_mul,linear_homogeneous_polynomial_eval,linear_homogeneous_polynomial_eval,hv,zero_mul] at h
  exact hb h

end OctonionRank
