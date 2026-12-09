import OctonionRank.LowerBound.CuspQuarticConic

/-! Exclusion of a cubic curve through eight labels (the base-point and twisted-cubic cases):
the plus split residual has degree at most seven, so it vanishes identically, and the plus
diagonal roots of the eight labels then lie on a line. -/

namespace OctonionRank

open Polynomial Module

variable {F : Type*} [Field F]

/-- A polynomial with more distinct roots among labelled parameters than its degree vanishes. -/
theorem poly_zero_of_roots (p : F[X]) (S : Finset (Fin 10)) (s : Fin 10 → F)
    (hs : Set.InjOn s S) (h : ∀ t ∈ S, p.eval (s t) = 0) (hd : p.natDegree < S.card) : p = 0 := by
  classical
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' p (S.image s)
  · intro x hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    exact h t ht
  · rwa [Finset.card_image_of_injOn hs]

theorem natDegree_le_of_X_pow_mul {p : F[X]} {n m : ℕ} (h : (X ^ n * p).natDegree ≤ m + n) :
    p.natDegree ≤ m := by
  by_cases hp : p = 0
  · simp [hp]
  · simp only [natDegree_X_pow_mul, hp, ne_eq, not_false_eq_true] at h; omega

theorem natDegree_le_of_X_mul {p : F[X]} {m : ℕ} (h : (X * p).natDegree ≤ m + 1) :
    p.natDegree ≤ m := by
  by_cases hp : p = 0
  · simp [hp]
  · simp only [natDegree_X_mul, hp, ne_eq, not_false_eq_true] at h; omega

namespace CuspCore

variable (D : CuspCore F)

/-- A covector vanishing along four labels of a curve is zero. -/
theorem form_zero {σ : Fin 4 → F[X]} {S : Finset (Fin 10)} {μ s : Fin 10 → F}
    (h : D.OnCurve σ S μ s) (hS : 4 ≤ S.card) {u : Vec 4 F} (hu : pull σ u = 0) : u = 0 := by
  classical
  obtain ⟨S', hS'S, hS'⟩ := Finset.exists_subset_card_eq hS
  exact D.four u S' hS' (fun t ht => by
    rw [D.dot_onCurve h _ (hS'S ht), hu, eval_zero, mul_zero])

theorem lA_ne_zero : D.lA ≠ 0 := by
  simpa using D.indepL.ne_zero 0

theorem xA_ne_zero : D.xA ≠ 0 := by
  simpa using D.indepM.ne_zero 0

/-- No cubic curve passes through eight labels. -/
theorem cubic_false [CharP F 2] {σ : Fin 4 → F[X]} (hdeg : ∀ k, (σ k).natDegree ≤ 3)
    (hB : pull σ D.xB = X ^ 2 * pull σ D.xA) (hL : pull σ D.lB = X * pull σ D.lA)
    {S : Finset (Fin 10)} {μ s : Fin 10 → F} (h : D.OnCurve σ S μ s)
    (hμ : ∀ t ∈ S, μ t ≠ 0) (hs : Set.InjOn s S) (hS : 8 ≤ S.card) : False := by
  set P := pull σ D.xA with hPdef
  set Xp := pull σ D.x3 with hXdef
  set H := pull σ D.lA with hHdef
  set L := pull σ D.l3 with hLdef
  have dP : P.natDegree ≤ 1 := by
    apply natDegree_le_of_X_pow_mul (n := 2)
    rw [← hB]; exact pull_natDegree_le hdeg _
  have dH : H.natDegree ≤ 2 := by
    apply natDegree_le_of_X_mul
    rw [← hL]; exact pull_natDegree_le hdeg _
  have dX : Xp.natDegree ≤ 3 := pull_natDegree_le hdeg _
  have dL : L.natDegree ≤ 3 := pull_natDegree_le hdeg _
  have hR : D.resP σ = 0 := by
    apply poly_zero_of_roots _ S s hs (fun t ht => D.resP_eval h ht (hμ t ht))
    have : (D.resP σ).natDegree ≤ 7 := by
      unfold resP
      apply natDegree_add_le_of_degree_le
      · exact natDegree_mul_le_of_le dP (natDegree_pow_le_of_le 2 dL) |>.trans (by norm_num)
      · exact natDegree_mul_le_of_le dX (natDegree_pow_le_of_le 2 dH) |>.trans (by norm_num)
    omega
  have hH : H ≠ 0 := fun h0 => D.lA_ne_zero (D.form_zero h (by omega) h0)
  have hP : P ≠ 0 := fun h0 => D.xA_ne_zero (D.form_zero h (by omega) h0)
  have hder := D.deriv_of_split σ hH hR
  have hPr : P = C (P.coeff 0) + C (P.coeff 1) * X + C 0 * X ^ 2 := by
    have := quad_repr (dP.trans (by norm_num))
    rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < 2)] at this
    exact this
  have hXr : Xp = C (Xp.coeff 0) + C (Xp.coeff 1) * X + C (Xp.coeff 2) * X ^ 2 +
      C (Xp.coeff 3) * X ^ 3 + C 0 * X ^ 4 := by
    have := quart_repr (dX.trans (by norm_num))
    rw [coeff_eq_zero_of_natDegree_lt (by omega : Xp.natDegree < 4)] at this
    exact this
  have dP' : derivative P = C (P.coeff 1) := by rw [congrArg derivative hPr, deriv_quad]
  have dX' : derivative Xp = C (Xp.coeff 1) + C (Xp.coeff 3) * X ^ 2 := by
    rw [congrArg derivative hXr, deriv_quart]
  rw [derivative_mul, dP', dX'] at hder
  by_cases hp1 : P.coeff 1 = 0
  · rw [hp1, C_0, zero_mul, zero_add] at hder
    obtain ⟨hx1, hx3⟩ := coeff_eq_zero_of_lin ((mul_eq_zero.mp hder).resolve_left hP)
    have hp0 : P.coeff 0 ≠ 0 := by
      intro h0; apply hP; rw [hPr, h0, hp1]; simp
    have eqP : P = C (P.coeff 0) := by
      conv_lhs => rw [hPr]
      simp [hp1]
    have eqX : Xp = C (Xp.coeff 0) + C (Xp.coeff 2) * X ^ 2 := by
      conv_lhs => rw [hXr]
      simp [hx1, hx3]
    apply D.line_false h (by omega) (Xp.coeff 0) (Xp.coeff 2) (P.coeff 0) hp0
    rw [pull_comb, hB, ← hPdef, ← hXdef]
    generalize P.coeff 0 = p0 at eqP ⊢
    generalize Xp.coeff 0 = x0 at eqX ⊢
    generalize Xp.coeff 2 = x2 at eqX ⊢
    rw [eqP, eqX]
    linear_combination (C x0 * C p0 + C x2 * X ^ 2 * C p0) * two_eq_zero_poly (F := F)
  · exact D.line_of_deriv h (by omega) hB _ _ _ hp1 hder

end CuspCore

end OctonionRank
