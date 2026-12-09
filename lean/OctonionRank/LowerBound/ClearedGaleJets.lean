import OctonionRank.LowerBound.GalePolynomialCoefficients
import OctonionRank.LowerBound.RadicalSchurJets

namespace OctonionRank

open Polynomial

variable {F n : Type*} [Field F] [Fintype n] [DecidableEq n]

omit [Fintype n] in
theorem polynomial_matrix_coeff_smul_identity (s : F[X]) (k : ℕ) :
    polynomialMatrixCoeff (s • (1 : Matrix n n F[X])) k = s.coeff k • (1 : Matrix n n F) := by
  apply Matrix.ext
  intro i j
  by_cases h : i=j <;> simp [polynomialMatrixCoeff,h]

theorem cleared_gale_inverse_sandwich
    (G M : Matrix n n F[X]) (d : F[X]) (hd : d.coeff 0 ≠ 0) (a : F)
    (hGM : G*M = (X^2 * (C a*d)) • 1) (hMG : M*G = (X^2 * (C a*d)) • 1)
    (K₀ K₁ K₂ : Matrix n n F)
    (h0 : polynomialMatrixCoeff G 0 = d.coeff 0 • K₀)
    (h1 : polynomialMatrixCoeff G 1 = d.coeff 1 • K₀ + d.coeff 0 • K₁)
    (h2 : polynomialMatrixCoeff G 2 = d.coeff 2 • K₀ + d.coeff 1 • K₁ + d.coeff 0 • K₂) :
    let R := polynomialMatrixCoeff M 0
    let T := polynomialMatrixCoeff M 1
    R*K₂*R - T*K₀*T = a • R := by
  dsimp only
  let R := polynomialMatrixCoeff M 0
  let T := polynomialMatrixCoeff M 1
  let U := polynomialMatrixCoeff M 2
  let G₀ := polynomialMatrixCoeff G 0
  let G₁ := polynomialMatrixCoeff G 1
  let G₂ := polynomialMatrixCoeff G 2
  let s := X^2 * (C a*d)
  have hs (j : ℕ) : s.coeff j = if 2 ≤ j then (C a*d).coeff (j-2) else 0 :=
    Polynomial.coeff_X_pow_mul' (C a*d) 2 j
  have hs0 : s.coeff 0 = 0 := by rw [hs,ite_eq_right (by decide : ¬ 2 ≤ 0)]
  have hs1 : s.coeff 1 = 0 := by rw [hs,ite_eq_right (by decide : ¬ 2 ≤ 1)]
  have hs2 : s.coeff 2 = a*d.coeff 0 := by rw [hs,ite_eq_left (by decide),Nat.sub_self,coeff_C_mul]
  have hRG : R*G₀ = 0 := by
    have h := congrArg (fun A => polynomialMatrixCoeff A 0) hMG
    change polynomialMatrixCoeff (M*G) 0 = polynomialMatrixCoeff (s • (1 : Matrix n n F[X])) 0 at h
    rw [polynomial_matrix_coeff_mul_zero,polynomial_matrix_coeff_smul_identity,hs0,zero_smul] at h
    exact h
  have hGR : G₀*R = 0 := by
    have h := congrArg (fun A => polynomialMatrixCoeff A 0) hGM
    change polynomialMatrixCoeff (G*M) 0 = polynomialMatrixCoeff (s • (1 : Matrix n n F[X])) 0 at h
    rw [polynomial_matrix_coeff_mul_zero,polynomial_matrix_coeff_smul_identity,hs0,zero_smul] at h
    exact h
  have hRG₁ : R*G₁ + T*G₀ = 0 := by
    have h := congrArg (fun A => polynomialMatrixCoeff A 1) hMG
    change polynomialMatrixCoeff (M*G) 1 = polynomialMatrixCoeff (s • (1 : Matrix n n F[X])) 1 at h
    rw [polynomial_matrix_coeff_mul_one,polynomial_matrix_coeff_smul_identity,hs1,zero_smul] at h
    exact h
  have hEq : G₀*U + G₁*T + G₂*R = (a*d.coeff 0) • 1 := by
    have h := congrArg (fun A => polynomialMatrixCoeff A 2) hGM
    change polynomialMatrixCoeff (G*M) 2 = polynomialMatrixCoeff (s • (1 : Matrix n n F[X])) 2 at h
    rw [polynomial_matrix_coeff_mul_two,polynomial_matrix_coeff_smul_identity,hs2] at h
    exact h
  have hId := normalized_inverse_second_order_identity G₀ R G₁ G₂ T U (a*d.coeff 0) hRG hRG₁ hEq
  have hCancel : Function.Injective (fun A : Matrix n n F => d.coeff 0 • A) :=
    smul_right_injective (Matrix n n F) hd
  have hRK₀ : R*K₀ = 0 := by
    apply hCancel
    change d.coeff 0 • (R*K₀) = d.coeff 0 • (0 : Matrix n n F)
    rw [smul_zero,← Matrix.mul_smul,← h0]
    exact hRG
  have hGK : R*G₁*R = 0 := by
    rw [eq_neg_of_add_eq_zero_left hRG₁,Matrix.neg_mul,Matrix.mul_assoc,hGR,Matrix.mul_zero,neg_zero]
  have hRK₁ : R*K₁*R = 0 := by
    apply hCancel
    change d.coeff 0 • (R*K₁*R) = d.coeff 0 • (0 : Matrix n n F)
    rw [smul_zero,← Matrix.smul_mul,← Matrix.mul_smul]
    have h : G₁ = d.coeff 1 • K₀ + d.coeff 0 • K₁ := h1
    rw [h,Matrix.mul_add,Matrix.mul_smul,hRK₀,smul_zero,zero_add] at hGK
    exact hGK
  have hSand : R*G₂*R = d.coeff 0 • (R*K₂*R) := by
    have h : G₂ = d.coeff 2 • K₀ + d.coeff 1 • K₁ + d.coeff 0 • K₂ := h2
    rw [h,Matrix.mul_add,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_smul,hRK₀,
      smul_zero,zero_add,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,hRK₁,smul_zero,zero_add]
  have hMiddle : T*G₀*T = d.coeff 0 • (T*K₀*T) := by
    change T*polynomialMatrixCoeff G 0*T = _
    rw [h0,Matrix.mul_smul,Matrix.smul_mul]
  rw [hSand,hMiddle,← smul_sub,mul_comm a,← smul_smul] at hId
  exact hCancel hId

end OctonionRank
