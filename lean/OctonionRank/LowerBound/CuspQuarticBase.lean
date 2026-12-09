import OctonionRank.LowerBound.CuspQuarticCubic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.RingTheory.Coprime.Lemmas

/-! Helper lemmas for the base-point analysis of the curve `ρ`: covectors killing four labels
vanish, proportional labels are excluded, the first coordinate polynomial is nonzero, and the
coordinates may be divided by a common monic factor.  The conclusion that `ρ` has no base
points, has exact degree four, and carries every label is proved in `CuspQuarticOnCurve`. -/

namespace OctonionRank

open Polynomial Module

variable {F : Type*} [Field F]

namespace CuspCore

variable (D : CuspCore F)

theorem pair_eq_dot (a z : Vec 4 F) : pair a z = dot a z := rfl

/-- A nonzero covector cannot kill four labels. -/
theorem kill_four {l : Vec 4 F} (hl : l ≠ 0) {S : Finset (Fin 10)} (hS : 4 ≤ S.card)
    (h : ∀ t ∈ S, dot l (D.r t) = 0) : False := by
  classical
  obtain ⟨S', hS'S, hS'⟩ := Finset.exists_subset_card_eq hS
  exact hl (D.four l S' hS' fun t ht => h t (hS'S ht))

/-- Two covectors killing the same three labels are proportional. -/
theorem prop_of_kill3 {u v : Vec 4 F} (hu : u ≠ 0) {S : Finset (Fin 10)} (hS : S.card = 3)
    (hu0 : ∀ t ∈ S, dot u (D.r t) = 0) (hv0 : ∀ t ∈ S, dot v (D.r t) = 0) :
    ∃ c : F, v = c • u := by
  classical
  obtain ⟨t₄, ht₄⟩ : ∃ t, t ∉ S := by
    by_contra h; push Not at h
    have : (Finset.univ : Finset (Fin 10)) ⊆ S := fun t _ => h t
    have := Finset.card_le_card this
    simp at this; omega
  have hS4 : (insert t₄ S).card = 4 := by rw [Finset.card_insert_of_notMem ht₄, hS]
  by_cases h4 : dot u (D.r t₄) = 0
  · exact (D.kill_four hu (by omega : 4 ≤ (insert t₄ S).card) fun t ht => by
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact h4
      · exact hu0 t ht).elim
  · refine ⟨dot v (D.r t₄) / dot u (D.r t₄), ?_⟩
    by_contra hne
    have hw : dot u (D.r t₄) • v - dot v (D.r t₄) • u ≠ 0 := by
      intro h0; apply hne
      funext i
      have := congrFun h0 i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp
      linear_combination this
    apply D.kill_four hw (by omega : 4 ≤ (insert t₄ S).card)
    intro t ht
    have e : dot (dot u (D.r t₄) • v - dot v (D.r t₄) • u) (D.r t) =
        dot u (D.r t₄) * dot v (D.r t) - dot v (D.r t₄) * dot u (D.r t) := by
      simp only [dot, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e]
    rcases Finset.mem_insert.mp ht with rfl | ht
    · ring
    · rw [hu0 t ht, hv0 t ht]; ring

theorem c1_ne_zero (a : F) : D.c1 a ≠ 0 := by
  intro h
  have := Fintype.linearIndependent_iff.mp D.indepM ![a ^ 2, 1, 0, 0] (by
    funext i
    have hi := congrFun h i
    simp only [c1, Pi.zero_apply] at hi
    simp [Fin.sum_univ_four]
    linear_combination hi)
  simpa using this 1

/-- Two distinct labels are not proportional. -/
theorem not_prop {t t' : Fin 10} (htt : t ≠ t') {c : F} (h : D.r t = c • D.r t') : False := by
  classical
  obtain ⟨s₁, s₂, h₁, h₂, h₁₂⟩ : ∃ s₁ s₂ : Fin 10, s₁ ∉ ({t, t'} : Finset _) ∧
      s₂ ∉ ({t, t', s₁} : Finset _) ∧ True := by
    obtain ⟨s₁, -, hs₁⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := ({t, t'} : Finset (Fin 10))) (t := Finset.univ)
      (by have := Finset.card_le_two (a := t) (b := t'); simp; omega)
    obtain ⟨s₂, -, hs₂⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := ({t, t', s₁} : Finset (Fin 10))) (t := Finset.univ)
      (by have := Finset.card_le_three (a := t) (b := t') (c := s₁); simp; omega)
    exact ⟨s₁, s₂, hs₁, hs₂, trivial⟩
  obtain ⟨l, hl, e1, e2, e3⟩ := exists_kill_three (D.r t') (D.r s₁) (D.r s₂)
  apply D.kill_four hl (S := {t, t', s₁, s₂})
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h₁ h₂
    rw [Finset.card_insert_of_notMem (by simp [htt, Ne.symm h₁.1, Ne.symm h₂.1]),
      Finset.card_insert_of_notMem (by simp [Ne.symm h₁.2, Ne.symm h₂.2.1]),
      Finset.card_insert_of_notMem (by simp [Ne.symm h₂.2.2])]
    simp
  · intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · rw [h]
      simp only [dot, Pi.smul_apply, smul_eq_mul]
      rw [show ∑ x, l x * (c * D.r t' x) = c * ∑ x, l x * D.r t' x by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring]
      rw [show (∑ x, l x * D.r t' x) = 0 from e1, mul_zero]
    · exact e1
    · exact e2
    · exact e3

/-- Division of the curve by a monic common divisor. -/
theorem div_curve {g : F[X]} (hg : g.Monic) (hdvd : ∀ k, g ∣ D.rho k) (k : Fin 4) :
    D.rho k = g * (D.rho k /ₘ g) := by
  have := modByMonic_add_div (D.rho k) g
  rw [(modByMonic_eq_zero_iff_dvd hg).mpr (hdvd k), zero_add] at this
  exact this.symm

end CuspCore

end OctonionRank
