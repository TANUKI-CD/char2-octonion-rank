import OctonionRank.LowerBound.CuspQuarticLine

/-! The line-or-conic exclusion.  Along a curve of degree four through all ten labels, the
condition `(P · X₃)' = 0` (with `P`, `X₃` the pullbacks of `xA`, `x3`) puts the plus diagonal
roots of all labels on a line or a conic.  Along a cubic through eight labels it puts them on a
line.  Both contradict the side conditions. -/

namespace OctonionRank

open Polynomial Module

variable {F : Type*} [Field F]

namespace CuspCore

variable (D : CuspCore F)

theorem pull_comb (σ : Fin 4 → F[X]) (a b c : F) :
    pull σ (a • D.xA + b • D.xB + c • D.x3) =
      C a * pull σ D.xA + C b * pull σ D.xB + C c * pull σ D.x3 := by
  rw [pull_add, pull_add, pull_smul, pull_smul, pull_smul]

theorem coeff_eq_zero_of_lin {a b : F} (h : C a + C b * X ^ 2 = (0 : F[X])) : a = 0 ∧ b = 0 := by
  have h0 := congrArg (fun p => coeff p 0) h
  have h2 := congrArg (fun p => coeff p 2) h
  simp at h0 h2
  exact ⟨h0, h2⟩

/-- The case `P' ≠ 0`: a line. -/
theorem line_of_deriv [CharP F 2] {σ : Fin 4 → F[X]} {S : Finset (Fin 10)} {μ s : Fin 10 → F}
    (h : D.OnCurve σ S μ s) (hS : 4 ≤ S.card) (hB : pull σ D.xB = X ^ 2 * pull σ D.xA)
    (p1 x1 x3 : F) (hp1 : p1 ≠ 0)
    (hder : C p1 * pull σ D.x3 + pull σ D.xA * (C x1 + C x3 * X ^ 2) = 0) : False := by
  apply D.line_false h hS (x1 / p1) (x3 / p1) 1 one_ne_zero
  rw [pull_comb, hB, C_1, one_mul]
  have : C p1 * (C (x1 / p1) * pull σ D.xA + C (x3 / p1) * (X ^ 2 * pull σ D.xA) +
      pull σ D.x3) = 0 := by
    rw [← hder]
    simp only [mul_add, ← mul_assoc, ← C_mul]
    field_simp
    ring
  exact (mul_eq_zero.mp this).resolve_left (by simpa using hp1)

/-- Exclusion of the identically split quartic through all labels. -/
theorem conic_false [CharP F 2] {σ : Fin 4 → F[X]} {μ s : Fin 10 → F}
    (h : D.OnCurve σ Finset.univ μ s) (hB : pull σ D.xB = X ^ 2 * pull σ D.xA)
    (hP : pull σ D.xA ≠ 0) (hdP : (pull σ D.xA).natDegree ≤ 2)
    (hdX : (pull σ D.x3).natDegree ≤ 4)
    (hder : derivative (pull σ D.xA * pull σ D.x3) = 0) : False := by
  set P := pull σ D.xA with hPdef
  set Xp := pull σ D.x3 with hXdef
  have hPr := quad_repr hdP
  have hXr := quart_repr hdX
  have dP : derivative P = C (P.coeff 1) := by rw [congrArg derivative hPr, deriv_quad]
  have dX : derivative Xp = C (Xp.coeff 1) + C (Xp.coeff 3) * X ^ 2 := by
    rw [congrArg derivative hXr, deriv_quart]
  rw [derivative_mul, dP, dX] at hder
  by_cases hp1 : P.coeff 1 = 0
  · rw [hp1, C_0, zero_mul, zero_add] at hder
    have hX' := coeff_eq_zero_of_lin ((mul_eq_zero.mp hder).resolve_left hP)
    obtain ⟨hx1, hx3⟩ := hX'
    have hq : ∀ t, Xp.coeff 0 * dot D.xA (D.r t) ^ 2 + Xp.coeff 4 * dot D.xB (D.r t) ^ 2 +
        0 * dot D.x3 (D.r t) ^ 2 + Xp.coeff 2 * (dot D.xA (D.r t) * dot D.xB (D.r t)) +
        P.coeff 0 * (dot D.xA (D.r t) * dot D.x3 (D.r t)) +
        P.coeff 2 * (dot D.xB (D.r t) * dot D.x3 (D.r t)) = 0 := by
      intro t
      have ht := Finset.mem_univ t
      rw [D.dot_onCurve h _ ht, D.dot_onCurve h _ ht, D.dot_onCurve h _ ht, hB, eval_mul,
        ← hPdef, ← hXdef]
      have eP : P.eval (s t) = P.coeff 0 + P.coeff 2 * s t ^ 2 := by
        conv_lhs => rw [hPr]
        simp [hp1]
      have eX : Xp.eval (s t) = Xp.coeff 0 + Xp.coeff 2 * s t ^ 2 + Xp.coeff 4 * s t ^ 4 := by
        conv_lhs => rw [hXr]
        simp [hx1, hx3]
      simp only [eval_pow, eval_X, eP, eX]
      linear_combination μ t ^ 2 * (P.coeff 0 + P.coeff 2 * s t ^ 2) ^ 2 *
        (Xp.coeff 0 + Xp.coeff 2 * s t ^ 2 + Xp.coeff 4 * s t ^ 4) * two_eq_zero_field (F := F)
    obtain ⟨-, -, -, -, h0, h2⟩ := D.conicP _ _ _ _ _ _ hq
    apply hP
    rw [hPr, h0, hp1, h2]; simp
  · exact D.line_of_deriv h (by simp) hB _ _ _ hp1 hder

end CuspCore

end OctonionRank
