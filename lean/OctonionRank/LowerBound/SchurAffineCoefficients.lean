import OctonionRank.LowerBound.GalePolynomialCoefficients
import Mathlib.Tactic.Abel

namespace OctonionRank

open Polynomial Matrix

variable {F m n : Type*} [Field F]

noncomputable def affinePolynomialMatrix (A B : Matrix m n F) : Matrix m n F[X] :=
  A.map C + (X : F[X]) • B.map C

theorem affine_polynomial_matrix_coeff_zero (A B : Matrix m n F) :
    polynomialMatrixCoeff (affinePolynomialMatrix A B) 0 = A := by
  apply Matrix.ext
  intro i j
  simp [affinePolynomialMatrix,polynomialMatrixCoeff,Matrix.smul_apply,smul_eq_mul]

theorem affine_polynomial_matrix_coeff_one (A B : Matrix m n F) :
    polynomialMatrixCoeff (affinePolynomialMatrix A B) 1 = B := by
  apply Matrix.ext
  intro i j
  simp [affinePolynomialMatrix,polynomialMatrixCoeff,Matrix.smul_apply,smul_eq_mul]

theorem polynomial_matrix_coeff_sub (A B : Matrix m n F[X]) (k : ℕ) :
    polynomialMatrixCoeff (A-B) k = polynomialMatrixCoeff A k - polynomialMatrixCoeff B k := by
  apply Matrix.ext
  intro i j
  exact Polynomial.coeff_sub _ _ _

private theorem polynomial_matrix_coeff_square_multiple (A : Matrix m n F[X]) (a : F) (k : ℕ)
    (hk : k < 2) : polynomialMatrixCoeff ((X^2 * C a) • A) k = 0 := by
  apply Matrix.ext
  intro i j
  change (((X^2 * C a) * A i j).coeff k) = 0
  rw [mul_assoc,Polynomial.coeff_X_pow_mul',ite_eq_right (Nat.not_le_of_gt hk)]

theorem affine_schur_numerator_first_coefficients [Fintype m]
    (P₀ P₁ : Matrix m n F) (Q₀ Q₁ : Matrix n m F) (H₀ H₁ : Matrix m m F)
    (J : Matrix n n F[X]) (a : F) :
    let M := (X^2 * C a) • J - affinePolynomialMatrix Q₀ Q₁ * affinePolynomialMatrix H₀ H₁ *
      affinePolynomialMatrix P₀ P₁
    polynomialMatrixCoeff M 0 = -(Q₀*H₀*P₀) ∧
      polynomialMatrixCoeff M 1 = -(Q₁*H₀*P₀ + Q₀*H₁*P₀ + Q₀*H₀*P₁) := by
  dsimp only
  constructor
  · rw [polynomial_matrix_coeff_sub,polynomial_matrix_coeff_square_multiple J a 0 (by decide)]
    simp only [polynomial_matrix_coeff_mul_zero,affine_polynomial_matrix_coeff_zero,zero_sub]
  · rw [polynomial_matrix_coeff_sub,polynomial_matrix_coeff_square_multiple J a 1 (by decide)]
    simp only [polynomial_matrix_coeff_mul_one,polynomial_matrix_coeff_mul_zero,
      affine_polynomial_matrix_coeff_zero,affine_polynomial_matrix_coeff_one,zero_sub,Matrix.add_mul]
    abel

variable {W : Type*} [AddCommGroup W] [Module F W]

def affineSchurFirstCoeff [Fintype m]
    (P₀ : Matrix m n F) (Q₀ : Matrix n m F) (H₀ : Matrix m m F)
    (P₁ : W →ₗ[F] Matrix m n F) (Q₁ : W →ₗ[F] Matrix n m F) (H₁ : W →ₗ[F] Matrix m m F) :
    W →ₗ[F] Matrix n n F where
  toFun w := -(Q₁ w*H₀*P₀ + Q₀*H₁ w*P₀ + Q₀*H₀*P₁ w)
  map_add' x y := by
    simp only [map_add,Matrix.add_mul,Matrix.mul_add]
    abel
  map_smul' s x := by
    simp only [RingHom.id_apply,map_smul,Matrix.mul_smul,Matrix.smul_mul,smul_add,smul_neg]

end OctonionRank
