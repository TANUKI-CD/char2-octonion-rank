import OctonionRank.LowerBound.GalePolynomialCoefficients
import OctonionRank.LowerBound.ScaledSchurComplement
import Mathlib.LinearAlgebra.Matrix.Reindex

namespace OctonionRank

open Polynomial Matrix
open scoped BigOperators

variable {F ι κ : Type*} [Field F]
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem polynomial_diagonal_numerator_product
    (S : Finset ι) (a b : ι → F) (hA : ∀ i ∉ S, a i = 0 ∧ b i ≠ 0) :
    diagonal (polynomialLinearWeights a b) * diagonal (polynomialExceptionalInverseNumerator S a b) =
      (X * polynomialRegularDenominator S a b) • (1 : Matrix ι ι F[X]) ∧
    diagonal (polynomialExceptionalInverseNumerator S a b) * diagonal (polynomialLinearWeights a b) =
      (X * polynomialRegularDenominator S a b) • (1 : Matrix ι ι F[X]) := by
  have h : ∀ i, polynomialLinearWeights a b i * polynomialExceptionalInverseNumerator S a b i =
      X * polynomialRegularDenominator S a b :=
    polynomial_weight_and_inverse_numerator_product S a b hA
  have h' (i : ι) : polynomialExceptionalInverseNumerator S a b i * polynomialLinearWeights a b i =
      X * polynomialRegularDenominator S a b := (mul_comm _ _).trans (h i)
  constructor <;> rw [Matrix.diagonal_mul_diagonal] <;> apply Matrix.ext <;> intro i j <;>
    by_cases e : i = j <;> simp [e,h,h']

theorem completed_term_inverse_product
    (E : Matrix κ ι F[X]) (E' : Matrix ι κ F[X]) (B : Matrix ι κ F[X]) (B' : Matrix κ ι F[X])
    (hE : E*E' = 1) (hE' : E'*E = 1) (hB : B*B' = 1) (hB' : B'*B = 1)
    (D H : Matrix ι ι F[X]) (s : F[X]) (hDH : D*H = s • 1) (hHD : H*D = s • 1) :
    (E*D*B) * (B'*H*E') = s • 1 ∧ (B'*H*E') * (E*D*B) = s • 1 := by
  constructor
  · calc
      E*D*B*(B'*H*E') = E*(D*(B*B')*H)*E' := by
        simp only [Matrix.mul_assoc]
      _ = s • 1 := by
        rw [hB,Matrix.mul_one,hDH,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,hE]
  · calc
      B'*H*E'*(E*D*B) = B'*(H*(E'*E)*D)*B := by
        simp only [Matrix.mul_assoc]
      _ = s • 1 := by
        rw [hE',Matrix.mul_one,hHD,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,hB']

theorem polynomial_corner_numerator_from_zero_exceptional_sum
    {m n : Type*}
    (E : Matrix n ι F) (B : Matrix ι m F)
    (S : Finset ι) (a b : ι → F)
    (hExceptional : ∑ i ∈ Finset.univ \ S, (b i)⁻¹ • Matrix.of (fun j k => E j i * B i k) = 0) :
    E.map C * diagonal (polynomialExceptionalInverseNumerator S a b) * B.map C =
      (X : F[X]) • polynomialComparisonNumerator S a b (fun i => Matrix.of (fun j k => E j i * B i k)) := by
  classical
  apply Matrix.ext
  intro j k
  let entry := Matrix.entryLinearMap F F j k
  have hCoord : (∑ i ∈ Finset.univ \ S, (b i)⁻¹ * (E j i * B i k)) = 0 :=
    (map_sum entry _ _).symm.trans ((congrArg entry hExceptional).trans (map_zero entry))
  have h0 : (∑ i ∈ Finset.univ \ S, C ((b i)⁻¹) * (C (E j i) * C (B i k))) = 0 := by
    calc
      _ = ∑ i ∈ Finset.univ \ S, C ((b i)⁻¹ * (E j i * B i k)) := by simp only [map_mul]
      _ = C (∑ i ∈ Finset.univ \ S, (b i)⁻¹ * (E j i * B i k)) := (map_sum C _ _).symm
      _ = 0 := by rw [hCoord,map_zero]
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_diagonal]
  change (∑ i, C (E j i) * polynomialExceptionalInverseNumerator S a b i * C (B i k)) =
    X * (polynomialComparisonNumerator S a b (fun i => Matrix.of (fun j k => E j i * B i k))) j k
  have hNumerator : (polynomialComparisonNumerator S a b (fun i => Matrix.of (fun j k => E j i * B i k))) j k =
      ∑ i ∈ S, polynomialRegularInverseNumerator S a b i * (C (E j i) * C (B i k)) := by
    change (Matrix.entryLinearMap F[X] F[X] j k) (polynomialComparisonNumerator S a b
      (fun i => Matrix.of (fun j k => E j i * B i k))) = _
    rw [polynomialComparisonNumerator,map_sum]
    simp only [map_smul,Matrix.entryLinearMap_apply,Matrix.map_apply,Matrix.of_apply,map_mul,smul_eq_mul]
  rw [hNumerator]
  rw [Finset.mul_sum]
  have hActive :
      (∑ i ∈ S, C (E j i) * polynomialExceptionalInverseNumerator S a b i * C (B i k)) =
        ∑ i ∈ S, X * (polynomialRegularInverseNumerator S a b i * (C (E j i) * C (B i k))) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [polynomialExceptionalInverseNumerator,ite_eq_left hi,add_zero]
    ring
  have hZ : (∑ i ∈ Finset.univ \ S, C (E j i)*polynomialExceptionalInverseNumerator S a b i*C (B i k)) = 0 := by
    calc
      _ = polynomialRegularDenominator S a b * (∑ i ∈ Finset.univ \ S, C ((b i)⁻¹) * (C (E j i) * C (B i k))) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        have h : i ∉ S := (Finset.mem_sdiff.mp hi).2
        rw [polynomialExceptionalInverseNumerator,polynomialRegularInverseNumerator,
          ite_eq_right h,ite_eq_right h,mul_zero,zero_add]
        ring
      _ = 0 := by rw [h0,mul_zero]
  rw [← Finset.sum_sdiff (Finset.subset_univ S)
    (f := fun i => C (E j i) * polynomialExceptionalInverseNumerator S a b i * C (B i k)),
    hActive,hZ,zero_add]

end OctonionRank
