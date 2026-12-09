import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

namespace OctonionRank

open Polynomial
open scoped BigOperators

variable {F ι : Type*} [Field F]

theorem polynomial_coeff_divided_linear
    (a b : F) (ha : a ≠ 0) (D P : F[X])
    (h : D = (C a + X*C b)*P) :
    P.coeff 0 = D.coeff 0 / a ∧
    P.coeff 1 = D.coeff 1 / a - D.coeff 0 * b / a^2 ∧
    P.coeff 2 = D.coeff 2 / a - D.coeff 1 * b / a^2 + D.coeff 0 * b^2 / a^3 := by
  have h0 := congrArg (fun p : F[X] => p.coeff 0) h
  have h1 := congrArg (fun p : F[X] => p.coeff 1) h
  have h2 := congrArg (fun p : F[X] => p.coeff 2) h
  change D.coeff 0 = ((C a + X*C b)*P).coeff 0 at h0
  change D.coeff 1 = ((C a + X*C b)*P).coeff (0+1) at h1
  change D.coeff 2 = ((C a + X*C b)*P).coeff (1+1) at h2
  rw [add_mul,mul_assoc,coeff_add,coeff_C_mul,coeff_X_mul_zero,add_zero] at h0
  rw [add_mul,mul_assoc,coeff_add,coeff_C_mul,coeff_X_mul,coeff_C_mul] at h1 h2
  refine ⟨?_,?_,?_⟩ <;> field_simp
  · linear_combination -h0
  · linear_combination -a*h1 + b*h0
  · linear_combination -a^2*h2 + (a*b)*h1 - b^2*h0

variable [DecidableEq ι]

noncomputable def polynomialLinearWeights (a b : ι → F) (i : ι) : F[X] := C (a i) + X*C (b i)

noncomputable def polynomialRegularDenominator (S : Finset ι) (a b : ι → F) : F[X] :=
  ∏ i ∈ S, polynomialLinearWeights a b i

noncomputable def polynomialRegularInverseNumerator (S : Finset ι) (a b : ι → F) (i : ι) : F[X] :=
  if i ∈ S then polynomialRegularDenominator (S.erase i) a b else 0

noncomputable def polynomialExceptionalInverseNumerator (S : Finset ι) (a b : ι → F) (i : ι) : F[X] :=
  X * polynomialRegularInverseNumerator S a b i +
    if i ∈ S then 0 else polynomialRegularDenominator S a b * C ((b i)⁻¹)

theorem polynomial_weight_and_inverse_numerator_product
    (S : Finset ι) (a b : ι → F) (hA : ∀ i ∉ S, a i = 0 ∧ b i ≠ 0) (i : ι) :
    polynomialLinearWeights a b i * polynomialExceptionalInverseNumerator S a b i =
      X * polynomialRegularDenominator S a b := by
  by_cases hi : i ∈ S
  · rw [polynomialExceptionalInverseNumerator,polynomialRegularInverseNumerator,
      ite_eq_left hi,ite_eq_left hi,add_zero,mul_left_comm]
    congr 1
    exact Finset.mul_prod_erase S (polynomialLinearWeights a b) hi
  · obtain ⟨ha,hb⟩ := hA i hi
    rw [polynomialExceptionalInverseNumerator,polynomialRegularInverseNumerator,
      ite_eq_right hi,ite_eq_right hi,mul_zero,zero_add,polynomialLinearWeights,ha,map_zero,zero_add,mul_assoc]
    congr 1
    rw [mul_comm (polynomialRegularDenominator S a b),← mul_assoc,← map_mul,mul_inv_cancel₀ hb,
      map_one,one_mul]

omit [DecidableEq ι] in
theorem polynomial_regular_denominator_constant
    (S : Finset ι) (a b : ι → F) :
    (polynomialRegularDenominator S a b).coeff 0 = ∏ i ∈ S, a i := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  change Polynomial.evalRingHom (0 : F) (∏ i ∈ S, polynomialLinearWeights a b i) = _
  rw [map_prod]
  simp [polynomialLinearWeights,Polynomial.coe_evalRingHom]

theorem polynomial_regular_inverse_numerator_coefficients
    (S : Finset ι) (a b : ι → F) (i : ι) (hi : i ∈ S) (ha : a i ≠ 0) :
    let D := polynomialRegularDenominator S a b
    let P := polynomialRegularInverseNumerator S a b i
    P.coeff 0 = D.coeff 0 / a i ∧
      P.coeff 1 = D.coeff 1 / a i - D.coeff 0 * b i / a i^2 ∧
      P.coeff 2 = D.coeff 2 / a i - D.coeff 1 * b i / a i^2 + D.coeff 0 * b i^2 / a i^3 := by
  dsimp only
  apply polynomial_coeff_divided_linear _ _ ha
  rw [polynomialRegularInverseNumerator,ite_eq_left hi]
  exact (Finset.mul_prod_erase S (polynomialLinearWeights a b) hi).symm

end OctonionRank
