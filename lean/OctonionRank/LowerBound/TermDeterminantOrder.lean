import OctonionRank.LowerBound.GalePolynomialWeights
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace OctonionRank

open Polynomial Matrix
open scoped BigOperators

variable {F ι : Type*} [Field F] [DecidableEq ι]

private theorem nonzero_polynomial_product_order
    (S : Finset ι) (p : ι → F[X]) (h : ∀ i ∈ S, p i ≠ 0) :
    (∏ i ∈ S, p i) ≠ 0 ∧
      (∏ i ∈ S, p i).natTrailingDegree = ∑ i ∈ S, (p i).natTrailingDegree := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hpi := h i (Finset.mem_insert_self _ _)
    obtain ⟨hS,hOrd⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    rw [Finset.prod_insert hi,Finset.sum_insert hi,natTrailingDegree_mul hpi hS,hOrd]
    exact ⟨mul_ne_zero hpi hS,rfl⟩

theorem polynomial_diagonal_weights_determinant_order [Fintype ι]
    (a b : ι → F) (S : Finset ι) (hA : ∀ i ∈ S, a i ≠ 0)
    (hZ : ∀ i ∉ S, a i = 0 ∧ b i ≠ 0) :
    let p := (diagonal (polynomialLinearWeights a b)).det
    p ≠ 0 ∧ p.natTrailingDegree = (Finset.univ \ S).card := by
  classical
  dsimp only
  have hWeights (i : ι) : polynomialLinearWeights a b i ≠ 0 ∧
      (polynomialLinearWeights a b i).natTrailingDegree = if i ∈ S then 0 else 1 := by
    by_cases hi : i ∈ S
    · have ha : (polynomialLinearWeights a b i).coeff 0 ≠ 0 := by
        simpa [polynomialLinearWeights,coeff_add,coeff_X_mul_zero] using hA i hi
      exact ⟨fun h => ha (by rw [h,coeff_zero]),by
        rw [ite_eq_left hi,natTrailingDegree_eq_zero]
        exact Or.inr ha⟩
    · obtain ⟨ha,hb⟩ := hZ i hi
      rw [polynomialLinearWeights,ha,map_zero,zero_add,ite_eq_right hi,
        natTrailingDegree_mul X_ne_zero (C_ne_zero.mpr hb),natTrailingDegree_X,natTrailingDegree_C,add_zero]
      exact ⟨mul_ne_zero X_ne_zero (C_ne_zero.mpr hb),rfl⟩
  rw [det_diagonal]
  obtain ⟨hp,hOrd⟩ := nonzero_polynomial_product_order Finset.univ (polynomialLinearWeights a b)
    (fun i _ => (hWeights i).1)
  refine ⟨hp,hOrd.trans ?_⟩
  simp only [fun i => (hWeights i).2]
  rw [← Finset.sum_sdiff (Finset.subset_univ S) (f := fun i => if i ∈ S then 0 else 1)]
  have hS : (∑ i ∈ S, if i ∈ S then 0 else 1) = 0 := Finset.sum_eq_zero (fun i hi => ite_eq_left hi)
  rw [hS,add_zero]
  trans ∑ _i ∈ Finset.univ \ S, 1
  · exact Finset.sum_congr rfl (fun i hi => ite_eq_right (Finset.mem_sdiff.mp hi).2)
  simp

theorem completed_polynomial_determinant_order [Fintype ι]
    (E D B : Matrix ι ι F[X]) (e b : F) (he : e ≠ 0) (hb : b ≠ 0)
    (hE : E.det = C e) (hB : B.det = C b) (hD : D.det ≠ 0) :
    (E*D*B).det ≠ 0 ∧ (E*D*B).det.natTrailingDegree = D.det.natTrailingDegree := by
  rw [det_mul,det_mul,hE,hB]
  have hce := C_ne_zero.mpr he
  have hcb := C_ne_zero.mpr hb
  refine ⟨mul_ne_zero (mul_ne_zero hce hD) hcb,?_⟩
  rw [natTrailingDegree_mul (mul_ne_zero hce hD) hcb,natTrailingDegree_mul hce hD,
    natTrailingDegree_C,natTrailingDegree_C,zero_add,add_zero]

theorem completed_term_polynomial_order [Fintype ι] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : κ ≃ ι) (E : Matrix κ ι F) (E' : Matrix ι κ F)
    (B : Matrix ι κ F) (B' : Matrix κ ι F) (hE : E*E' = 1) (hB : B'*B = 1)
    (D : Matrix ι ι F[X]) (hD : D.det ≠ 0) :
    let P := E.map C * D * B.map C
    P.det ≠ 0 ∧ P.det.natTrailingDegree = D.det.natTrailingDegree := by
  dsimp only
  let O := E.submatrix id e
  let I := B.submatrix e id
  let D' := D.submatrix e e
  have ho : O * E'.submatrix e id = 1 := by
    change E.submatrix id e * E'.submatrix e id = _
    rw [Matrix.submatrix_mul_equiv,hE,Matrix.submatrix_id_id]
  have hi : B'.submatrix id e * I = 1 := by
    change B'.submatrix id e * B.submatrix e id = _
    rw [Matrix.submatrix_mul_equiv,hB,Matrix.submatrix_id_id]
  have hOut : O.det ≠ 0 := by
    have h := congrArg Matrix.det ho
    rw [Matrix.det_mul,Matrix.det_one] at h
    exact left_ne_zero_of_mul (h.symm ▸ one_ne_zero)
  have hIn : I.det ≠ 0 := by
    have h := congrArg Matrix.det hi
    rw [Matrix.det_mul,Matrix.det_one] at h
    exact right_ne_zero_of_mul (h.symm ▸ one_ne_zero)
  have hDet : D'.det = D.det := Matrix.det_submatrix_equiv_self e D
  have hFactor : O.map C * D' * I.map C = E.map C * D * B.map C := by
    change (E.map C).submatrix id e * D.submatrix e e * (B.map C).submatrix e id = _
    rw [Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,Matrix.submatrix_id_id]
  rw [← hFactor,← hDet]
  exact completed_polynomial_determinant_order _ _ _ _ _ hOut hIn
    ((Polynomial.C : F →+* F[X]).map_det O).symm ((Polynomial.C : F →+* F[X]).map_det I).symm
    (hDet.symm ▸ hD)

end OctonionRank
