import OctonionRank.LowerBound.CuspQuarticCurve
import Mathlib.Algebra.Polynomial.Roots

/-! Exclusion of identically split curves.  If the plus split residual vanishes identically
along a curve through the labels, the diagonal roots `(xA, xB, x3)` of the labels lie on a line
or a conic, contradicting the independence of the diagonal roots or the full-span condition. -/

namespace OctonionRank

open Polynomial Module

variable {F : Type*} [Field F]

theorem quad_repr {p : F[X]} (h : p.natDegree ≤ 2) :
    p = C (p.coeff 0) + C (p.coeff 1) * X + C (p.coeff 2) * X ^ 2 := by
  conv_lhs => rw [as_sum_range' p 3 (by omega)]
  simp [Finset.sum_range_succ, ← C_mul_X_pow_eq_monomial]

theorem quart_repr {p : F[X]} (h : p.natDegree ≤ 4) :
    p = C (p.coeff 0) + C (p.coeff 1) * X + C (p.coeff 2) * X ^ 2 + C (p.coeff 3) * X ^ 3 +
      C (p.coeff 4) * X ^ 4 := by
  conv_lhs => rw [as_sum_range' p 5 (by omega)]
  simp [Finset.sum_range_succ, ← C_mul_X_pow_eq_monomial]

theorem deriv_quad [CharP F 2] (a b c : F) :
    derivative (C a + C b * X + C c * X ^ 2) = C b := by
  simp only [derivative_add, derivative_C, derivative_C_mul_X, derivative_C_mul_X_pow]
  have h2 := two_eq_zero_field (F := F)
  simp [h2]

theorem deriv_quart [CharP F 2] (a b c d e : F) :
    derivative (C a + C b * X + C c * X ^ 2 + C d * X ^ 3 + C e * X ^ 4) = C b + C d * X ^ 2 := by
  simp only [derivative_add, derivative_C, derivative_C_mul_X, derivative_C_mul_X_pow]
  have h2 := two_eq_zero_field (F := F)
  have h4 : (4 : F) = 0 := by
    have : (4 : F) = 2 * 2 := by norm_num
    rw [this, h2, mul_zero]
  have h3 : (3 : F) = 1 := by
    have : (3 : F) = 2 + 1 := by norm_num
    rw [this, h2, zero_add]
  simp [h2, h4, h3]

theorem deriv_sq [CharP F 2] (p : F[X]) : derivative (p ^ 2) = 0 := by
  rw [derivative_pow]
  have : ((2 : ℕ) : F) = 0 := by exact_mod_cast two_eq_zero_field (F := F)
  rw [this, C_0, zero_mul, zero_mul]

namespace CuspCore

variable (D : CuspCore F)

/-- Labels lying on a curve `σ` at parameters `s`. -/
def OnCurve (σ : Fin 4 → F[X]) (S : Finset (Fin 10)) (μ s : Fin 10 → F) : Prop :=
  ∀ t ∈ S, D.r t = μ t • vev σ (s t)

theorem dot_onCurve {σ : Fin 4 → F[X]} {S : Finset (Fin 10)} {μ s : Fin 10 → F}
    (h : D.OnCurve σ S μ s) (u : Vec 4 F) {t : Fin 10} (ht : t ∈ S) :
    dot u (D.r t) = μ t * (pull σ u).eval (s t) := by
  rw [h t ht, pull_eval]
  simp [dot, Finset.mul_sum, mul_left_comm]

/-- A covector involving `x3` cannot vanish along four labels of a curve. -/
theorem line_false {σ : Fin 4 → F[X]} {S : Finset (Fin 10)} {μ s : Fin 10 → F}
    (h : D.OnCurve σ S μ s) (hS : 4 ≤ S.card) (a b c : F) (hc : c ≠ 0)
    (hk : pull σ (a • D.xA + b • D.xB + c • D.x3) = 0) : False := by
  classical
  obtain ⟨S', hS'S, hS'⟩ := Finset.exists_subset_card_eq hS
  have hz := D.four (a • D.xA + b • D.xB + c • D.x3) S' hS' (fun t ht => by
    rw [D.dot_onCurve h _ (hS'S ht), hk, eval_zero, mul_zero])
  have := Fintype.linearIndependent_iff.mp D.indepM ![a, b, c, 0] (by
    simpa [Fin.sum_univ_four] using hz)
  exact hc (this 2)

/-- The plus split residual along a curve. -/
noncomputable def resP (σ : Fin 4 → F[X]) : F[X] :=
  pull σ D.xA * pull σ D.l3 ^ 2 + pull σ D.x3 * pull σ D.lA ^ 2

theorem resP_eval [CharP F 2] {σ : Fin 4 → F[X]} {S : Finset (Fin 10)} {μ s : Fin 10 → F}
    (h : D.OnCurve σ S μ s) {t : Fin 10} (ht : t ∈ S) (hμ : μ t ≠ 0) :
    (D.resP σ).eval (s t) = 0 := by
  have e := D.splitP t
  rw [D.dot_onCurve h _ ht, D.dot_onCurve h _ ht, D.dot_onCurve h _ ht,
    D.dot_onCurve h _ ht] at e
  have h3 : μ t ^ 3 * (D.resP σ).eval (s t) = 0 := by
    simp only [resP, eval_add, eval_mul, eval_pow]
    linear_combination e + μ t ^ 3 * (pull σ D.x3).eval (s t) *
      (pull σ D.lA).eval (s t) ^ 2 * two_eq_zero_field (F := F)
  exact (mul_eq_zero.mp h3).resolve_left (pow_ne_zero 3 hμ)

/-- An identically split curve has `(P · X₃)' = 0`. -/
theorem deriv_of_split [CharP F 2] (σ : Fin 4 → F[X]) (hH : pull σ D.lA ≠ 0)
    (hR : D.resP σ = 0) : derivative (pull σ D.xA * pull σ D.x3) = 0 := by
  set P := pull σ D.xA
  set L := pull σ D.l3
  set Xp := pull σ D.x3
  set H := pull σ D.lA
  have hR' : P * L ^ 2 = Xp * H ^ 2 := by
    have : P * L ^ 2 + Xp * H ^ 2 = 0 := hR
    linear_combination this - Xp * H ^ 2 * two_eq_zero_poly (F := F)
  have hd := congrArg derivative hR'
  simp only [derivative_mul, deriv_sq, mul_zero, add_zero] at hd
  have : derivative (P * Xp) * H ^ 2 = 0 := by
    rw [derivative_mul]
    linear_combination (-derivative P) * hR' + (-P) * hd +
      P * derivative P * L ^ 2 * two_eq_zero_poly (F := F)
  exact (mul_eq_zero.mp this).resolve_right (pow_ne_zero 2 hH)

end CuspCore

end OctonionRank
