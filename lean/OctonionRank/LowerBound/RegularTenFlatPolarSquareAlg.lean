import OctonionRank.LowerBound.RegularTenFlatPolarSquare

/-! Algebraic lemmas for the complementary case with a square label: polar parts and
diagonals of dyads whose factors lie in a common plane, and the polynomial quotient by a
pair of coprime even quadratics. -/

namespace OctonionRank

open Module Polynomial

variable {F : Type*} [Field F]

/-- Coordinatewise product of two vectors. -/
def vmul {n : ℕ} (u v : Fin n → F) : Fin n → F := fun i => u i * v i

theorem polarPart_combination [CharP F 2] (P Q : Vec 4 F) (p1 p2 q1 q2 : F) :
    RegularSide.polarPart (dyadMatrix (p1 • P + p2 • Q) (q1 • P + q2 • Q)) =
      (p1 * q2 + p2 * q1) • RegularSide.polarPart (dyadMatrix P Q) := by
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  ext i j
  simp only [polarPart_dyadMatrix, Matrix.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (p1 * q1 * P i * P j + p2 * q2 * Q i * Q j) * h2

theorem diag_combination (P Q : Vec 4 F) (p1 p2 q1 q2 : F) :
    (fun i => (p1 • P + p2 • Q) i * (q1 • P + q2 • Q) i) =
      (p1 * q2 + p2 * q1) • vmul P Q + (p1 * q1) • vsq P + (p2 * q2) • vsq Q := by
  funext i
  simp only [vmul, vsq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Quotient of two proportional cubic polynomials by two coprime even quadratics. -/
theorem even_quadratic_quotient {b10 b12 b20 b22 : F} (hΔ : b10 * b22 - b12 * b20 ≠ 0)
    {A1 A2 : F[X]} (h1 : A1.natDegree ≤ 3) (h2 : A2.natDegree ≤ 3)
    (hH : A1 * (C b20 + C b22 * X ^ 2) = A2 * (C b10 + C b12 * X ^ 2)) :
    ∃ k0 k1 : F, A1 = (C k0 + C k1 * X) * (C b10 + C b12 * X ^ 2) ∧
      A2 = (C k0 + C k1 * X) * (C b20 + C b22 * X ^ 2) := by
  set Δ := b10 * b22 - b12 * b20
  let κ : F[X] := C Δ⁻¹ * (C b22 * A1 - C b12 * A2)
  have hk1 : κ * (C b10 + C b12 * X ^ 2) = A1 := by
    have : κ * (C b10 + C b12 * X ^ 2) =
        C Δ⁻¹ * (A1 * (C b22 * (C b10 + C b12 * X ^ 2) - C b12 * (C b20 + C b22 * X ^ 2))) := by
      simp only [κ]
      linear_combination (C Δ⁻¹ * C b12) * hH
    rw [this]
    have e : C b22 * (C b10 + C b12 * X ^ 2) - C b12 * (C b20 + C b22 * X ^ 2) = C Δ := by
      simp only [Δ, C_sub, C_mul]; ring
    rw [e, ← mul_assoc, mul_comm (C Δ⁻¹), mul_assoc, ← C_mul, inv_mul_cancel₀ hΔ, C_1, mul_one]
  have hk2 : κ * (C b20 + C b22 * X ^ 2) = A2 := by
    have : κ * (C b20 + C b22 * X ^ 2) =
        C Δ⁻¹ * (A2 * (C b22 * (C b10 + C b12 * X ^ 2) - C b12 * (C b20 + C b22 * X ^ 2))) := by
      simp only [κ]
      linear_combination (C Δ⁻¹ * C b22) * hH
    rw [this]
    have e : C b22 * (C b10 + C b12 * X ^ 2) - C b12 * (C b20 + C b22 * X ^ 2) = C Δ := by
      simp only [Δ, C_sub, C_mul]; ring
    rw [e, ← mul_assoc, mul_comm (C Δ⁻¹), mul_assoc, ← C_mul, inv_mul_cancel₀ hΔ, C_1, mul_one]
  have hdeg : κ.natDegree ≤ 1 := by
    by_cases hκ : κ = 0
    · rw [hκ]; simp
    by_cases hb12 : b12 = 0
    · have hb22 : b22 ≠ 0 := by
        intro h; apply hΔ; simp [Δ, h, hb12]
      have hB : (C b20 + C b22 * X ^ 2 : F[X]).natDegree = 2 := by
        rw [add_comm, natDegree_add_C, natDegree_C_mul_X_pow 2 b22 hb22]
      have hB0 : (C b20 + C b22 * X ^ 2 : F[X]) ≠ 0 := by
        intro h; rw [h, natDegree_zero] at hB; omega
      have := natDegree_mul hκ hB0
      rw [hk2, hB] at this
      omega
    · have hB : (C b10 + C b12 * X ^ 2 : F[X]).natDegree = 2 := by
        rw [add_comm, natDegree_add_C, natDegree_C_mul_X_pow 2 b12 hb12]
      have hB0 : (C b10 + C b12 * X ^ 2 : F[X]) ≠ 0 := by
        intro h; rw [h, natDegree_zero] at hB; omega
      have := natDegree_mul hκ hB0
      rw [hk1, hB] at this
      omega
  have hκeq := eq_X_add_C_of_natDegree_le_one hdeg
  refine ⟨κ.coeff 0, κ.coeff 1, ?_, ?_⟩
  · rw [← hk1]; congr 1; rw [hκeq]; simp; ring
  · rw [← hk2]; congr 1; rw [hκeq]; simp; ring

end OctonionRank
