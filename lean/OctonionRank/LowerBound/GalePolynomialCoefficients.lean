import OctonionRank.LowerBound.GalePolynomialWeights
import Mathlib.Data.Finset.NatAntidiagonal

namespace OctonionRank

open Polynomial Matrix
open scoped BigOperators

variable {F ι m n l : Type*} [Field F]

def polynomialMatrixCoeff (A : Matrix m n F[X]) (k : ℕ) : Matrix m n F :=
  fun i j => (A i j).coeff k

theorem polynomial_matrix_coeff_mul [Fintype l]
    (A : Matrix m l F[X]) (B : Matrix l n F[X]) (k : ℕ) :
    polynomialMatrixCoeff (A*B) k = ∑ s ∈ Finset.antidiagonal k,
      polynomialMatrixCoeff A s.1 * polynomialMatrixCoeff B s.2 := by
  apply Matrix.ext
  intro i j
  simp only [polynomialMatrixCoeff,Matrix.mul_apply,finsetSum_coeff,Matrix.sum_apply,coeff_mul]
  rw [Finset.sum_comm]

theorem polynomial_matrix_coeff_mul_zero [Fintype l]
    (A : Matrix m l F[X]) (B : Matrix l n F[X]) :
    polynomialMatrixCoeff (A*B) 0 = polynomialMatrixCoeff A 0 * polynomialMatrixCoeff B 0 := by
  rw [polynomial_matrix_coeff_mul,Finset.Nat.antidiagonal_zero,Finset.sum_singleton]

theorem polynomial_matrix_coeff_mul_one [Fintype l]
    (A : Matrix m l F[X]) (B : Matrix l n F[X]) :
    polynomialMatrixCoeff (A*B) 1 =
      polynomialMatrixCoeff A 0 * polynomialMatrixCoeff B 1 +
        polynomialMatrixCoeff A 1 * polynomialMatrixCoeff B 0 := by
  have h : Finset.antidiagonal (1 : ℕ) = {(0,1),(1,0)} := by decide
  rw [polynomial_matrix_coeff_mul,h,Finset.sum_insert (by decide),Finset.sum_singleton]

theorem polynomial_matrix_coeff_mul_two [Fintype l]
    (A : Matrix m l F[X]) (B : Matrix l n F[X]) :
    polynomialMatrixCoeff (A*B) 2 =
      polynomialMatrixCoeff A 0 * polynomialMatrixCoeff B 2 +
      polynomialMatrixCoeff A 1 * polynomialMatrixCoeff B 1 +
      polynomialMatrixCoeff A 2 * polynomialMatrixCoeff B 0 := by
  have h : Finset.antidiagonal (2 : ℕ) = {(0,2),(1,1),(2,0)} := by decide
  rw [polynomial_matrix_coeff_mul,h,Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton]
  rw [add_assoc]

variable [DecidableEq ι]

noncomputable def polynomialComparisonNumerator
    (S : Finset ι) (a b : ι → F) (U : ι → Matrix m n F) : Matrix m n F[X] :=
  ∑ i ∈ S, polynomialRegularInverseNumerator S a b i • (U i).map C

theorem polynomial_comparison_numerator_coeff
    (S : Finset ι) (a b : ι → F) (U : ι → Matrix m n F) (k : ℕ) :
    polynomialMatrixCoeff (polynomialComparisonNumerator S a b U) k =
      ∑ i ∈ S, (polynomialRegularInverseNumerator S a b i).coeff k • U i := by
  ext i j
  simp [polynomialComparisonNumerator,polynomialMatrixCoeff,Matrix.sum_apply,Matrix.smul_apply,
    smul_eq_mul,Matrix.map_apply,finsetSum_coeff,Polynomial.coeff_mul_C]

omit [DecidableEq ι] in
theorem polynomial_comparison_second_coeff_additive [CharP F 2]
    (S : Finset ι) (a b c : ι → F) (U : ι → Matrix m n F) :
    (∑ i ∈ S, ((b i + c i)^2 / (a i)^3) • U i) =
      (∑ i ∈ S, (b i^2 / (a i)^3) • U i) +
        ∑ i ∈ S, (c i^2 / (a i)^3) • U i := by
  have hTwo : (2 : F) = 0 := CharP.cast_eq_zero F 2
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have h : (b i+c i)^2 = b i^2+c i^2 := by linear_combination b i*c i*hTwo
  rw [h,add_div,add_smul]

theorem polynomial_comparison_numerator_first_three_coeffs
    (S : Finset ι) (a b : ι → F) (U : ι → Matrix m n F) (ha : ∀ i ∈ S, a i ≠ 0) :
    let d := polynomialRegularDenominator S a b
    let G := polynomialComparisonNumerator S a b U
    let K₀ := ∑ i ∈ S, (a i)⁻¹ • U i
    let K₁ := ∑ i ∈ S, (-(b i / (a i)^2)) • U i
    let K₂ := ∑ i ∈ S, (b i^2 / (a i)^3) • U i
    polynomialMatrixCoeff G 0 = d.coeff 0 • K₀ ∧
      polynomialMatrixCoeff G 1 = d.coeff 1 • K₀ + d.coeff 0 • K₁ ∧
      polynomialMatrixCoeff G 2 = d.coeff 2 • K₀ + d.coeff 1 • K₁ + d.coeff 0 • K₂ := by
  dsimp only
  let d := polynomialRegularDenominator S a b
  constructor
  · rw [polynomial_comparison_numerator_coeff,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [(polynomial_regular_inverse_numerator_coefficients S a b i hi (ha i hi)).1,smul_smul,div_eq_mul_inv]
  constructor
  · rw [polynomial_comparison_numerator_coeff,Finset.smul_sum,Finset.smul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [(polynomial_regular_inverse_numerator_coefficients S a b i hi (ha i hi)).2.1,smul_smul,smul_smul,
      ← add_smul,div_eq_mul_inv,sub_eq_add_neg,div_eq_mul_inv,div_eq_mul_inv]
    congr 1
    ring
  · simp only [polynomial_comparison_numerator_coeff,Finset.smul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [(polynomial_regular_inverse_numerator_coefficients S a b i hi (ha i hi)).2.2,
      smul_smul,smul_smul,smul_smul,← add_smul,← add_smul]
    congr 1
    simp only [div_eq_mul_inv]
    ring

end OctonionRank
