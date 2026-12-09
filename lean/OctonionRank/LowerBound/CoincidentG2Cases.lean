import OctonionRank.LowerBound.CoincidentG2Labels

/-! The polynomial case analysis of the `G2` corner.  The labels with `xA ≠ 0` are points
`(1, τ², λτ, Z)` in the basis `xA, xB, lA, l₃`; the plus split gives
`Z² = λ²τ² (X(τ) + ξ Z)` and the minus split `(M(τ) + μ Z)² = m(τ)² (Y(τ) + η Z)`.
Eliminating `Z²` gives `E Z + Φ = 0`.  If `E ≢ 0`, a degree-eight polynomial with nine roots
(counted with multiplicity) vanishes, so `Z` is a polynomial of degree at most two in `τ`.  If
`E ≡ 0`, then `η = 0`, `μ² ξ = 0`, and `Φ ≡ 0`. -/

namespace OctonionRank

open Polynomial

variable {F : Type*} [Field F]

theorem g2_natDegree_CX2 (c : F) : (C c * X ^ 2 : F[X]).natDegree ≤ 2 :=
  (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le 2)

variable [CharP F 2] [IsAlgClosed F]

/-- The case analysis: one of the three terminal configurations occurs. -/
theorem g2_cases [DecidableEq F] (T : Finset (Fin 10)) (τ Z : Fin 10 → F) (hT : 9 ≤ T.card)
    (hfib : ∀ e, (T.filter (fun t => τ t = e)).card ≤ 2)
    (hsep : ∀ t ∈ T, ∀ t' ∈ T, τ t = τ t' → Z t = Z t' → t = t')
    (lam ξ η μ : F) (hlam : lam ≠ 0) (Xp Yp Mp mp : F[X]) (hXd : Xp.natDegree ≤ 2)
    (hYd : Yp.natDegree ≤ 2) (hMd : Mp.natDegree ≤ 2) (hmd : mp.natDegree ≤ 1)
    (hm0 : mp.eval 0 ≠ 0)
    (hPt : ∀ t ∈ T, Z t ^ 2 = lam ^ 2 * τ t ^ 2 * (Xp.eval (τ t) + ξ * Z t))
    (hMt : ∀ t ∈ T, (Mp.eval (τ t) + μ * Z t) ^ 2 = mp.eval (τ t) ^ 2 * (Yp.eval (τ t) + η * Z t))
    (hQ : ∀ k : F[X], k.natDegree ≤ 2 → ∀ S : Finset (Fin 10), 4 ≤ S.card →
      (∀ t ∈ S, t ∈ T ∧ Z t = k.eval (τ t)) → False)
    (hM0 : ξ = 0 → η = 0 → False)
    (hL : μ = 0 → ∀ k : F[X], k.natDegree ≤ 1 → Mp = mp * k → False) : False := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  obtain ⟨E, hEdef⟩ : ∃ E : F[X], E = C (μ ^ 2 * lam ^ 2 * ξ) * X ^ 2 + C η * mp ^ 2 := ⟨_, rfl⟩
  obtain ⟨Φ, hΦdef⟩ : ∃ Φ : F[X], Φ = C (μ ^ 2 * lam ^ 2) * X ^ 2 * Xp + Mp ^ 2 + mp ^ 2 * Yp :=
    ⟨_, rfl⟩
  have hEe : ∀ s, E.eval s = μ ^ 2 * lam ^ 2 * ξ * s ^ 2 + η * mp.eval s ^ 2 := by
    intro s; rw [hEdef]; simp
  have hΦe : ∀ s, Φ.eval s =
      μ ^ 2 * lam ^ 2 * s ^ 2 * Xp.eval s + Mp.eval s ^ 2 + mp.eval s ^ 2 * Yp.eval s := by
    intro s; rw [hΦdef]; simp
  have hEd : E.natDegree ≤ 2 := by
    rw [hEdef]
    exact natDegree_add_le_of_degree_le (g2_natDegree_CX2 _)
      ((natDegree_C_mul_le _ _).trans ((natDegree_pow_le_of_le 2 hmd).trans (by omega)))
  have hΦd : Φ.natDegree ≤ 4 := by
    rw [hΦdef]
    refine natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le ?_ ?_) ?_
    · exact (natDegree_mul_le_of_le (g2_natDegree_CX2 _) hXd).trans (by omega)
    · exact (natDegree_pow_le_of_le 2 hMd).trans (by omega)
    · exact (natDegree_mul_le_of_le (natDegree_pow_le_of_le 2 hmd) hYd).trans (by omega)
  have hEΦ : ∀ t ∈ T, E.eval (τ t) * Z t + Φ.eval (τ t) = 0 := by
    intro t ht
    rw [hEe, hΦe]
    linear_combination hMt t ht - μ ^ 2 * hPt t ht +
      (-(Mp.eval (τ t)) * μ * Z t + Yp.eval (τ t) * mp.eval (τ t) ^ 2 +
        η * mp.eval (τ t) ^ 2 * Z t) * h2
  have hdouble : ∀ e, 2 ≤ (T.filter (fun t => τ t = e)).card → E.eval e = 0 ∧ Φ.eval e = 0 := by
    intro e he
    obtain ⟨t, ht, t', ht', hne⟩ := Finset.one_lt_card.mp he
    rw [Finset.mem_filter] at ht ht'
    have hZ : Z t ≠ Z t' := fun h => hne (hsep t ht.1 t' ht'.1 (ht.2.trans ht'.2.symm) h)
    have e1 := hEΦ t ht.1
    have e2 := hEΦ t' ht'.1
    rw [ht.2] at e1
    rw [ht'.2] at e2
    have : E.eval e * (Z t - Z t') = 0 := by linear_combination e1 - e2
    have hE0 := (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hZ)
    refine ⟨hE0, ?_⟩
    rw [hE0, zero_mul, zero_add] at e1
    exact e1
  by_cases hE : E = 0
  · -- `E ≡ 0`
    have hη : η = 0 := by
      have := hEe 0
      rw [hE, eval_zero] at this
      have h' : η * mp.eval 0 ^ 2 = 0 := by linear_combination -this
      exact (mul_eq_zero.mp h').resolve_right (pow_ne_zero 2 hm0)
    have hμξ : μ = 0 ∨ ξ = 0 := by
      have := hEe 1
      rw [hE, eval_zero, hη] at this
      have h' : (μ ^ 2 * ξ) * lam ^ 2 = 0 := by linear_combination -this
      rcases mul_eq_zero.mp ((mul_eq_zero.mp h').resolve_right (pow_ne_zero 2 hlam)) with h | h
      · exact Or.inl (pow_eq_zero_iff two_ne_zero |>.mp h)
      · exact Or.inr h
    have hΦ : Φ = 0 := by
      by_contra hΦ0
      have hroot : ∀ t ∈ T, Φ.IsRoot (τ t) := by
        intro t ht
        have := hEΦ t ht
        rw [hE, eval_zero, zero_mul, zero_add] at this
        exact this
      have := g2_fiber_pow hΦ0 2 T τ hroot hfib
      omega
    rcases hμξ with hμ | hξ
    · have hmp : mp ≠ 0 := by
        intro h; apply hm0; rw [h, eval_zero]
      obtain ⟨k, hk, hk2⟩ := g2_poly_quotient 0 Yp _ Mp mp rfl hmp (by
        rw [hΦdef, hμ] at hΦ
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, map_zero,
          zero_add] at hΦ
        linear_combination hΦ)
      have hkd := g2_natDegree_le_of_quad (n := 1) (k := k) (A := 0) (B := Yp) (by simp) hYd hk2
      exact hL hμ k hkd hk
    · exact hM0 hξ hη
  · -- `E ≢ 0`
    obtain ⟨A, hAdef⟩ : ∃ A : F[X], A = C (lam ^ 2 * ξ) * X ^ 2 := ⟨_, rfl⟩
    obtain ⟨B, hBdef⟩ : ∃ B : F[X], B = C (lam ^ 2) * X ^ 2 * Xp := ⟨_, rfl⟩
    have hAd : A.natDegree ≤ 2 := hAdef ▸ g2_natDegree_CX2 _
    have hBd : B.natDegree ≤ 4 := by
      rw [hBdef]; exact (natDegree_mul_le_of_le (g2_natDegree_CX2 _) hXd).trans (by omega)
    have hI : Φ ^ 2 + A * Φ * E + B * E ^ 2 = 0 := by
      by_contra hI0
      have hId : (Φ ^ 2 + A * Φ * E + B * E ^ 2).natDegree ≤ 8 := by
        refine natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le ?_ ?_) ?_
        · exact (natDegree_pow_le_of_le 2 hΦd).trans (by omega)
        · exact (natDegree_mul_le_of_le (natDegree_mul_le_of_le hAd hΦd) hEd).trans (by omega)
        · exact (natDegree_mul_le_of_le hBd (natDegree_pow_le_of_le 2 hEd)).trans (by omega)
      have hcard := g2_card_le_natDegree (p := Φ ^ 2 + A * Φ * E + B * E ^ 2) T τ fun e =>
        g2_fiber_le_mult hI0 T τ e (hfib e) (fun t ht hte => by
          subst hte
          have h1 := hEΦ t ht
          have h3 := hPt t ht
          simp only [IsRoot, eval_add, eval_mul, eval_pow]
          rw [hAdef, hBdef]
          simp only [eval_mul, eval_C, eval_pow, eval_X]
          linear_combination E.eval (τ t) ^ 2 * h3 +
            (Φ.eval (τ t) - E.eval (τ t) * Z t + lam ^ 2 * ξ * τ t ^ 2 * E.eval (τ t)) * h1 +
            E.eval (τ t) ^ 2 * Xp.eval (τ t) * lam ^ 2 * τ t ^ 2 * h2)
          (fun he => by
            obtain ⟨hE0, hΦ0⟩ := hdouble e he
            have dE : X - C e ∣ E := dvd_iff_isRoot.mpr hE0
            have dΦ : X - C e ∣ Φ := dvd_iff_isRoot.mpr hΦ0
            refine dvd_add (dvd_add (pow_dvd_pow_of_dvd dΦ 2) ?_) ?_
            · rw [pow_two, mul_assoc]; exact dvd_mul_of_dvd_right (mul_dvd_mul dΦ dE) _
            · exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd dE 2) _)
      omega
    obtain ⟨k, hk, hk2⟩ := g2_poly_quotient A B _ Φ E rfl hE hI
    have hkd := g2_natDegree_le_of_quad (n := 2) hAd hBd hk2
    -- labels with `E(τ) ≠ 0`
    have hzero : (T.filter (fun t => E.eval (τ t) = 0)).card ≤ 4 := by
      have := g2_fiber_pow hE 2 (T.filter (fun t => E.eval (τ t) = 0)) τ
        (fun t ht => (Finset.mem_filter.mp ht).2)
        (fun e => (Finset.card_le_card (fun t ht => by
          simp only [Finset.mem_filter] at ht ⊢; exact ⟨ht.1.1, ht.2⟩)).trans (hfib e))
      omega
    have hsplit := Finset.card_filter_add_card_filter_not (s := T)
      (fun t => E.eval (τ t) = 0)
    refine hQ (-k) (by rwa [natDegree_neg]) (T.filter (fun t => ¬ E.eval (τ t) = 0))
      (by omega) fun t ht => ?_
    rw [Finset.mem_filter] at ht
    refine ⟨ht.1, ?_⟩
    have h1 := hEΦ t ht.1
    rw [hk, eval_mul] at h1
    have : E.eval (τ t) * (Z t - (-k).eval (τ t)) = 0 := by
      rw [eval_neg]; linear_combination h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left ht.2)

end OctonionRank
