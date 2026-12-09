import OctonionRank.LowerBound.CoincidentG2Poly
import OctonionRank.LowerBound.TwoQuadricsCoincident
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Linear-algebra and counting helpers for the `G2` corner: expansion in a basis of four
covectors, independence of shifted families, the `four` condition on larger label sets, and
explicit polynomials of low degree with their evaluations. -/

namespace OctonionRank

open Polynomial

variable {F : Type*} [Field F]

theorem g2_dot_comb4 (u0 u1 u2 u3 x : Vec 4 F) (c0 c1 c2 c3 : F) :
    dot (c0 • u0 + c1 • u1 + c2 • u2 + c3 • u3) x =
      c0 * dot u0 x + c1 * dot u1 x + c2 * dot u2 x + c3 * dot u3 x := by
  simp only [dot, Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem g2_dot_comb3 (u0 u1 u2 x : Vec 4 F) (c0 c1 c2 : F) :
    dot (c0 • u0 + c1 • u1 + c2 • u2) x = c0 * dot u0 x + c1 * dot u1 x + c2 * dot u2 x := by
  simp only [dot, Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem g2_dot_sub_smul (u v x : Vec 4 F) (c : F) :
    dot (u - c • v) x = dot u x - c * dot v x := by
  simp only [dot, Fin.sum_univ_four, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Four independent covectors span all covectors. -/
theorem g2_span4 {u0 u1 u2 u3 : Vec 4 F} (hu : LinearIndependent F ![u0, u1, u2, u3])
    (v : Vec 4 F) : ∃ c0 c1 c2 c3 : F, v = c0 • u0 + c1 • u1 + c2 • u2 + c3 • u3 := by
  let b := basisOfLinearIndependentOfCardEqFinrank hu
      (by rw [Fintype.card_fin, Module.finrank_fintype_fun_eq_card, Fintype.card_fin])
  refine ⟨b.repr v 0, b.repr v 1, b.repr v 2, b.repr v 3, ?_⟩
  conv_lhs => rw [← b.sum_repr v]
  simp [b, Fin.sum_univ_four]

/-- Subtracting multiples of the first covector keeps the other three independent. -/
theorem g2_indep_shift3 {u0 u1 u2 u3 : Vec 4 F} (hu : LinearIndependent F ![u0, u1, u2, u3])
    (s t w : F) : LinearIndependent F ![u1 - s • u0, u2 - t • u0, u3 - w • u0] := by
  rw [Fintype.linearIndependent_iff] at hu ⊢
  intro g hg
  rw [Fin.sum_univ_three] at hg
  have h := hu ![-(g 0 * s + g 1 * t + g 2 * w), g 0, g 1, g 2] (by
    rw [Fin.sum_univ_four, ← hg]
    ext j
    simp
    ring)
  intro i
  fin_cases i
  · exact h 1
  · exact h 2
  · exact h 3

theorem g2_indep_shift2 {u0 u1 u2 u3 : Vec 4 F} (hu : LinearIndependent F ![u0, u1, u2, u3])
    (s t : F) : LinearIndependent F ![u1 - s • u0, u2 - t • u0] := by
  have h := (g2_indep_shift3 hu s t 0).comp ![0, 1] (by decide)
  convert h using 1
  funext i; fin_cases i <;> rfl

theorem g2_indep_first3 {u0 u1 u2 u3 : Vec 4 F} (hu : LinearIndependent F ![u0, u1, u2, u3]) :
    LinearIndependent F ![u0, u1, u2] := by
  have h := hu.comp ![0, 1, 2] (by decide)
  convert h using 1
  funext i; fin_cases i <;> rfl

/-- A covector killing at least four labels vanishes. -/
theorem g2_four_zero {r : Fin 10 → Vec 4 F}
    (four : ∀ (c : Vec 4 F) (S : Finset (Fin 10)), S.card = 4 → (∀ t ∈ S, dot c (r t) = 0) → c = 0)
    (c : Vec 4 F) (S : Finset (Fin 10)) (hS : 4 ≤ S.card) (h : ∀ t ∈ S, dot c (r t) = 0) :
    c = 0 := by
  obtain ⟨S', hS'S, hS'⟩ := Finset.exists_subset_card_eq hS
  exact four c S' hS' fun t ht => h t (hS'S ht)

/-- An explicit polynomial of degree at most two. -/
theorem g2_quad_poly (c0 c1 c2 : F) :
    ∃ p : F[X], p.natDegree ≤ 2 ∧ ∀ s, p.eval s = c0 + c1 * s + c2 * s ^ 2 := by
  refine ⟨C c0 + C c1 * X + C c2 * X ^ 2, ?_, fun s => by simp⟩
  refine natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le ?_ ?_) ?_
  · rw [natDegree_C]; omega
  · exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X]; omega)
  · exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le 2)

/-- The coefficients of an explicit quadratic polynomial that vanishes identically. -/
theorem g2_quad_eq_zero {c0 c1 c2 : F} (h : C c0 + C c1 * X + C c2 * X ^ 2 = (0 : F[X])) :
    c0 = 0 ∧ c1 = 0 ∧ c2 = 0 := by
  have h0 := congrArg (coeff · 0) h
  have h1 := congrArg (coeff · 1) h
  have h2 := congrArg (coeff · 2) h
  simp [coeff_X, coeff_C] at h0 h1 h2
  exact ⟨h0, h1, h2⟩

end OctonionRank
