import OctonionRank.LowerBound.CuspQuarticIdent

/-! The cusp and the normal form outside the coincident-scroll case.  In the eliminated identity
`Z² = P Yp Ξ²`, either `Ξ ≠ 0`, which forces `(P Xp)' = 0` and contradicts the full-span
condition, or `Ξ = 0`, so that `G` is a multiple of `H`.  A common root of `H` and `G` is a
cusp of `ρ`: the derivative vector is killed by the three parameter covectors.  If `H` is
constant the cusp is at infinity.  The cusp is not a label, since the plus residual would get a
double root. -/

namespace OctonionRank

open Polynomial Module

variable {F : Type*} [Field F]

theorem pair_derivative (u v : Fin 4 → F[X]) (h : pair u v = 0) :
    pair (fun k => derivative (u k)) v + pair u (fun k => derivative (v k)) = 0 := by
  have := congrArg derivative h
  simp only [pair, derivative_sum, derivative_mul, Finset.sum_add_distrib, derivative_zero] at this
  simpa [pair] using this

theorem eval_pair (u v : Fin 4 → F[X]) (a : F) :
    (pair u v).eval a = pair (vev u a) (vev v a) := by
  simp [pair, vev, eval_finsetSum]

namespace CuspCore

variable (D : CuspCore F)

theorem vev_P1 (a : F) : vev D.P1 a = D.c1 a := by funext i; simp [vev, P1, c1]; ring
theorem vev_P2 (a : F) : vev D.P2 a = D.c2 a := by funext i; simp [vev, P2, c2]; ring
theorem vev_P3 (a : F) : vev D.P3 a = D.c3 a := by funext i; simp [vev, P3, c3]; ring

theorem pair_C (u : Vec 4 F) (σ : Fin 4 → F[X]) : pair (fun k => C (u k)) σ = pull σ u := rfl

variable [CharP F 2]

/-- A common root of `H` and `G` off the base points is a cusp. -/
theorem cusp_vector {a : F} (ha : vev D.rho a ≠ 0) (hH : (pull D.rho D.lA).eval a = 0)
    (hG : (pull D.rho D.mA).eval a = 0) :
    ∃ κ : F, vev (fun k => derivative (D.rho k)) a = κ • vev D.rho a := by
  have d1 := pair_derivative D.P1 D.rho (pair_cross_left D.P1 D.P2 D.P3)
  have d2 := pair_derivative D.P2 D.rho (pair_cross_mid D.P1 D.P2 D.P3)
  have d3 := pair_derivative D.P3 D.rho (pair_cross_right D.P1 D.P2 D.P3)
  have e1 : (fun k => derivative (D.P1 k)) = 0 := by
    funext k
    simp only [P1, derivative_add, derivative_C, derivative_mul, derivative_X_pow, Pi.zero_apply]
    simp [two_eq_zero_field (F := F)]
  have e2 : (fun k => derivative (D.P2 k)) = fun k => C (D.lA k) := by
    funext k; simp [P2]
  have e3 : (fun k => derivative (D.P3 k)) = fun k => C (D.mA k) := by
    funext k; simp [P3]
  rw [e1] at d1
  rw [e2, pair_C] at d2
  rw [e3, pair_C] at d3
  have z1 : pair (D.c1 a) (vev (fun k => derivative (D.rho k)) a) = 0 := by
    have := congrArg (Polynomial.eval a) d1
    rw [eval_add, eval_pair, eval_pair, eval_zero] at this
    rw [← D.vev_P1]
    simpa [pair, vev] using this
  have z2 : pair (D.c2 a) (vev (fun k => derivative (D.rho k)) a) = 0 := by
    have := congrArg (Polynomial.eval a) d2
    rw [eval_add, eval_pair, eval_zero, hH, zero_add] at this
    rw [← D.vev_P2]; exact this
  have z3 : pair (D.c3 a) (vev (fun k => derivative (D.rho k)) a) = 0 := by
    have := congrArg (Polynomial.eval a) d3
    rw [eval_add, eval_pair, eval_zero, hG, zero_add] at this
    rw [← D.vev_P3]; exact this
  rw [D.vev_rho] at ha ⊢
  exact eq_smul_cross z1 z2 z3 ha

/-- The top coefficient vector of `ρ`. -/
theorem rho_coeff4 : (fun k => (D.rho k).coeff 4) = cross3 D.xA D.lA D.mA := by
  funext k
  have h := cross3_expand (fun i => C (D.xB i)) (fun i => C (D.xA i)) (fun i => C (D.lB i))
    (fun i => C (D.lA i)) (fun i => C (D.mB i)) (fun i => C (D.mA i)) X k
  have hm : ∀ u v w : Vec 4 F, cross3 (fun i => C (u i)) (fun i => C (v i)) (fun i => C (w i)) k =
      C (cross3 u v w k) := fun u v w => (cross3_map C u v w k).symm
  simp only [hm] at h
  simp only [rho]
  have hP : D.P1 = fun i => C (D.xB i) + X ^ 2 * C (D.xA i) := rfl
  have hQ : D.P2 = fun i => C (D.lB i) + X * C (D.lA i) := rfl
  have hR : D.P3 = fun i => C (D.mB i) + X * C (D.mA i) := rfl
  rw [hP, hQ, hR, h]
  simp [coeff_X_pow_mul', coeff_X_mul, coeff_C]

end CuspCore

end OctonionRank

namespace OctonionRank

open Polynomial Module

variable {F : Type*} [Field F]

namespace CuspCore

variable (D : CuspCore F) [CharP F 2]

/-- The cusp is not at a label parameter. -/
theorem cusp_not_label (hρ : ¬ D.Coincident) {a κ : F}
    (hcusp : vev (fun k => derivative (D.rho k)) a = κ • vev D.rho a)
    (hH : (pull D.rho D.lA).eval a = 0) : ∀ t, D.τ t ≠ a := by
  classical
  intro t₀ ht₀
  obtain ⟨μ, hμ, hon⟩ := D.all_on_curve hρ
  have hinj := D.tau_injective hρ
  set R := D.resP D.rho with hRdef
  have hRa : R.eval a = 0 := by rw [← ht₀]; exact D.resP_eval hon (Finset.mem_univ t₀) (hμ t₀)
  have hP' : (derivative (pull D.rho D.xA)).eval a = κ * (pull D.rho D.xA).eval a := by
    rw [pull_derivative, pull_eval, pull_eval, hcusp]
    simp [dot, Finset.mul_sum, mul_left_comm]
  have hR' : (derivative R).eval a = 0 := by
    have e : derivative R = derivative (pull D.rho D.xA) * pull D.rho D.l3 ^ 2 +
        derivative (pull D.rho D.x3) * pull D.rho D.lA ^ 2 := by
      simp only [hRdef, resP, derivative_add, derivative_mul, deriv_sq, mul_zero, add_zero]
    rw [e]
    simp only [eval_add, eval_mul, eval_pow, hH, hP']
    have := hRa
    simp only [hRdef, resP, eval_add, eval_mul, eval_pow, hH] at this
    linear_combination κ * this
  obtain ⟨Q₁, hQ₁⟩ : ∃ Q₁, R = (X - C a) * Q₁ :=
    ⟨R /ₘ (X - C a), (mul_divByMonic_eq_iff_isRoot.mpr hRa).symm⟩
  have hQ₁a : Q₁.eval a = 0 := by
    have := hR'
    rw [hQ₁, derivative_mul] at this
    simpa using this
  obtain ⟨Q₂, hQ₂⟩ : ∃ Q₂, Q₁ = (X - C a) * Q₂ :=
    ⟨Q₁ /ₘ (X - C a), (mul_divByMonic_eq_iff_isRoot.mpr hQ₁a).symm⟩
  have hR2 : R = (X - C a) ^ 2 * Q₂ := by rw [hQ₁, hQ₂]; ring
  have hQ₂0 : Q₂ = 0 := by
    apply poly_zero_of_roots Q₂ (Finset.univ.erase t₀) D.τ (fun _ _ _ _ h => hinj h)
    · intro t ht
      have hR0 := D.resP_eval hon (Finset.mem_univ t) (hμ t)
      rw [← hRdef, hR2, eval_mul] at hR0
      have hne : (X - C a : F[X]).eval (D.τ t) ^ 2 ≠ 0 := by
        rw [eval_sub, eval_X, eval_C]
        exact pow_ne_zero 2 (sub_ne_zero.mpr fun h => (Finset.mem_erase.mp ht).1
          (hinj (h.trans ht₀.symm)))
      rw [eval_pow] at hR0
      exact (mul_eq_zero.mp hR0).resolve_left hne
    · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      by_contra h9
      have hQ : Q₂ ≠ 0 := by rintro rfl; simp at h9
      have := D.resP_deg
      rw [← hRdef, hR2, natDegree_mul (pow_ne_zero 2 (X_sub_C_ne_zero a)) hQ,
        natDegree_pow, natDegree_X_sub_C] at this
      omega
  apply D.resP_top_ne hρ
  rw [← hRdef, hR2, hQ₂0, mul_zero, coeff_zero]

omit [CharP F 2] in
/-- In the Ξ = 0 case `H` and `G` have a common root, possibly at infinity. -/
theorem common_root [IsAlgClosed F] {H G w w' : F[X]} {sp sm : F} (hsp : sp ≠ 0)
    (hw : w.natDegree ≤ 1) (hw' : w'.natDegree ≤ 1) (hw'0 : w' ≠ 0)
    (hH : H.natDegree ≤ 3) (hG : G.natDegree ≤ 3) (hH0 : H ≠ 0)
    (hGH : C sp * w' * G = C sm * w * H) :
    (H.natDegree ≤ 2 ∧ G.natDegree ≤ 2) ∨ ∃ a, H.eval a = 0 ∧ G.eval a = 0 := by
  have hGeval : ∀ a, H.eval a = 0 → w'.eval a ≠ 0 → G.eval a = 0 := by
    intro a ha hwa
    have := congrArg (Polynomial.eval a) hGH
    simp only [eval_mul, eval_C, ha, mul_zero] at this
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero hsp hwa)
  by_cases h1 : ∃ a, H.eval a = 0 ∧ w'.eval a ≠ 0
  · obtain ⟨a, ha, hwa⟩ := h1
    exact Or.inr ⟨a, ha, hGeval a ha hwa⟩
  push Not at h1
  by_cases hroot : ∃ a, H.IsRoot a
  · obtain ⟨a₀, ha₀⟩ := hroot
    have hwa₀ : w'.eval a₀ = 0 := h1 a₀ ha₀.eq_zero
    -- `w'` is a nonzero multiple of `X - a₀`
    have hw'deg : w'.natDegree = 1 := by
      by_contra hne
      have h0 : w'.natDegree = 0 := by omega
      rw [eq_C_of_natDegree_eq_zero h0] at hwa₀ hw'0
      simp at hwa₀; exact hw'0 (by rw [hwa₀, C_0])
    obtain ⟨Q, hQ⟩ : X - C a₀ ∣ w' := dvd_iff_isRoot.mpr hwa₀
    obtain ⟨H₁, hH₁⟩ : X - C a₀ ∣ H := dvd_iff_isRoot.mpr ha₀
    have hQ0 : Q ≠ 0 := by rintro rfl; simp at hQ; exact hw'0 hQ
    have e : C sp * Q * G = C sm * w * H₁ := by
      apply mul_left_cancel₀ (X_sub_C_ne_zero a₀)
      calc (X - C a₀) * (C sp * Q * G) = C sp * w' * G := by rw [hQ]; ring
        _ = C sm * w * H := hGH
        _ = _ := by rw [hH₁]; ring
    have hQd : Q.natDegree = 0 := by
      have := congrArg natDegree hQ
      rw [natDegree_mul (X_sub_C_ne_zero a₀) hQ0, natDegree_X_sub_C] at this; omega
    by_cases hH₁a : H₁.eval a₀ = 0
    · refine Or.inr ⟨a₀, ha₀.eq_zero, ?_⟩
      have := congrArg (Polynomial.eval a₀) e
      simp only [eval_mul, eval_C, hH₁a, mul_zero] at this
      have hQa : Q.eval a₀ ≠ 0 := by
        rw [eq_C_of_natDegree_eq_zero hQd] at hQ0 ⊢; simpa using hQ0
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero hsp hQa)
    · -- `H₁` has no root, hence is constant
      have hH₁c : H₁.natDegree = 0 := by
        by_contra hne
        obtain ⟨b, hb⟩ := IsAlgClosed.exists_root H₁
          (fun h => hne (natDegree_eq_zero_iff_degree_le_zero.mpr h.le))
        have hbH : H.eval b = 0 := by rw [hH₁, eval_mul, hb.eq_zero, mul_zero]
        have hwb := h1 b hbH
        have hb' : b = a₀ := by
          rw [hQ, eval_mul, eval_sub, eval_X, eval_C] at hwb
          have hQb : Q.eval b ≠ 0 := by
            rw [eq_C_of_natDegree_eq_zero hQd] at hQ0 ⊢; simpa using hQ0
          exact sub_eq_zero.mp ((mul_eq_zero.mp hwb).resolve_right hQb)
        exact hH₁a (hb' ▸ hb.eq_zero)
      left
      have hHd : H.natDegree ≤ 1 := by
        rw [hH₁]; exact (natDegree_mul_le).trans (by rw [natDegree_X_sub_C, hH₁c])
      have hGd : G.natDegree ≤ 1 := by
        have h := congrArg natDegree e
        rcases eq_or_ne G 0 with hG0 | hG0
        · simp [hG0]
        rw [natDegree_mul (mul_ne_zero (C_ne_zero.mpr hsp) hQ0) hG0, natDegree_mul
          (C_ne_zero.mpr hsp) hQ0, natDegree_C, hQd] at h
        have : (C sm * w * H₁).natDegree ≤ 1 :=
          (natDegree_mul_le_of_le (natDegree_mul_le_of_le (natDegree_C sm).le hw)
            (le_of_eq hH₁c)).trans (by omega)
        omega
      omega
  · push Not at hroot
    have hHc : H.natDegree = 0 := by
      by_contra hne
      obtain ⟨b, hb⟩ := IsAlgClosed.exists_root H
        (fun h => hne (natDegree_eq_zero_iff_degree_le_zero.mpr h.le))
      exact hroot b hb
    left
    refine ⟨by omega, ?_⟩
    rcases eq_or_ne G 0 with hG0 | hG0
    · simp [hG0]
    have h := congrArg natDegree hGH
    rw [natDegree_mul (mul_ne_zero (C_ne_zero.mpr hsp) hw'0) hG0, natDegree_mul
      (C_ne_zero.mpr hsp) hw'0, natDegree_C] at h
    have : (C sm * w * H).natDegree ≤ 1 :=
      (natDegree_mul_le_of_le (natDegree_mul_le_of_le (natDegree_C sm).le hw) (le_of_eq hHc)).trans
        (by omega)
    omega

/-- The cuspidal normal form outside the coincident-scroll case. -/
theorem normal_form [IsAlgClosed F] (hρ : ¬ D.Coincident) :
    ∃ (c : Fin 4 → Vec 4 F) (κ : F) (τ lam : Fin 10 → F),
      LinearIndependent F c ∧ Function.Injective τ ∧ (∀ t, τ t ≠ 0) ∧
      ∀ t k, dot (c k) (D.r t) = lam t * cuspCurve κ (τ t) k := by
  obtain ⟨μ, hμ, hon⟩ := D.all_on_curve hρ
  have hinj := D.tau_injective hρ
  obtain ⟨hbase, hk4⟩ := D.rho_basefree hρ
  obtain ⟨sp, hsp⟩ := IsAlgClosed.exists_pow_nat_eq ((D.resP D.rho).coeff 10) (by norm_num : 0 < 2)
  obtain ⟨sm, hsm⟩ := IsAlgClosed.exists_pow_nat_eq ((D.resM D.rho).coeff 10) (by norm_num : 0 < 2)
  obtain ⟨sa, hsa⟩ := IsAlgClosed.exists_pow_nat_eq D.α (by norm_num : 0 < 2)
  obtain ⟨sb, hsb⟩ := IsAlgClosed.exists_pow_nat_eq D.β (by norm_num : 0 < 2)
  obtain ⟨sa2, hsa2⟩ := IsAlgClosed.exists_pow_nat_eq D.α' (by norm_num : 0 < 2)
  obtain ⟨sb2, hsb2⟩ := IsAlgClosed.exists_pow_nat_eq D.β' (by norm_num : 0 < 2)
  have hZ := D.xi_identity hρ sp sm sa sb sa2 sb2 hsp hsm hsa hsb hsa2 hsb2
  have hsp0 : sp ≠ 0 := by
    rintro rfl; apply D.resP_top_ne hρ; rw [← hsp]; ring
  have hw'0 : (C sa2 + C sb2 * X : F[X]) ≠ 0 := by
    intro h
    have h0 := congrArg (fun p => coeff p 0) h
    have h1 := congrArg (fun p => coeff p 1) h
    simp at h0 h1
    rcases D.hodge_ne with h' | h'
    · exact h' (by rw [← hsa2, h0]; ring)
    · exact h' (by rw [← hsb2, h1]; ring)
  have hH0 : pull D.rho D.lA ≠ 0 := fun h => D.lA_ne_zero (D.form_zero hon (by simp) h)
  set Ξ := C sp * (C sa2 + C sb2 * X) * pull D.rho D.mA +
    C sm * (C sa + C sb * X) * pull D.rho D.lA with hΞdef
  by_cases hΞ : Ξ = 0
  · have hGH : C sp * (C sa2 + C sb2 * X) * pull D.rho D.mA =
        C sm * (C sa + C sb * X) * pull D.rho D.lA := by
      linear_combination hΞ - C sm * (C sa + C sb * X) * pull D.rho D.lA *
        two_eq_zero_poly (F := F)
    rcases common_root hsp0 (by compute_degree) (by compute_degree) hw'0 D.rho_H_deg D.rho_G_deg
      hH0 hGH with ⟨hHd, hGd⟩ | ⟨a, ha, hGa⟩
    · -- cusp at infinity
      have z : ∀ u : Vec 4 F, (pull D.rho u).natDegree ≤ 2 → ∀ j, 3 ≤ j →
          dot u (fun k => (D.rho k).coeff j) = 0 := fun u hu j hj => by
        rw [← pull_coeff]; exact coeff_eq_zero_of_natDegree_lt (by omega)
      have hxA := z D.xA D.rho_P_deg
      have hlA := z D.lA hHd
      have hmA := z D.mA hGd
      have h4ne : cross3 D.xA D.lA D.mA ≠ 0 := by
        rw [← D.rho_coeff4]; obtain ⟨k, hk⟩ := hk4; exact fun h => hk (congrFun h k)
      obtain ⟨κ, hκ⟩ := eq_smul_cross (hxA 3 le_rfl) (hlA 3 le_rfl) (hmA 3 le_rfl) h4ne
      apply D.normal_form_of_cusp_infty D.rho_natDegree hμ hon hinj κ
      intro k
      have := congrFun hκ k
      rw [← D.rho_coeff4] at this
      simpa using this
    · -- a finite cusp
      obtain ⟨κ, hκ⟩ := D.cusp_vector (hbase a) ha hGa
      exact D.normal_form_of_cusp D.rho_natDegree hμ hon hinj a κ hκ
        (D.cusp_not_label hρ hκ ha)
  · exfalso
    have hdY : derivative (pull D.rho D.xA * pull D.rho D.y3) = 0 := by
      have := congrArg derivative hZ
      rw [deriv_sq, derivative_mul, deriv_sq, mul_zero, add_zero] at this
      exact (mul_eq_zero.mp this.symm).resolve_right (pow_ne_zero 2 hΞ)
    have hQ0 := congrArg derivative (D.hodge_rho hρ)
    have hw : ∀ a b : F, derivative (C a + C b * X ^ 2 : F[X]) = 0 := by
      intro a b
      simp; right; rw [one_add_one_eq_two]
      first | exact two_eq_zero_field (F := F) | exact two_eq_zero_poly (F := F)
    have e1 : derivative ((C D.α + C D.β * X ^ 2) * pull D.rho D.xA * pull D.rho D.y3) = 0 := by
      rw [mul_assoc, derivative_mul, hw, hdY]; ring
    have e2 : derivative (pull D.rho D.x3 * ((C D.α' + C D.β' * X ^ 2) * pull D.rho D.xA)) =
        (C D.α' + C D.β' * X ^ 2) * derivative (pull D.rho D.xA * pull D.rho D.x3) := by
      rw [show pull D.rho D.x3 * ((C D.α' + C D.β' * X ^ 2) * pull D.rho D.xA) =
        (C D.α' + C D.β' * X ^ 2) * (pull D.rho D.xA * pull D.rho D.x3) by ring,
        derivative_mul, hw]; ring
    rw [derivative_add, derivative_add, e1, e2, deriv_sq, derivative_zero, zero_add,
      add_zero] at hQ0
    have hw2 : (C D.α' + C D.β' * X ^ 2 : F[X]) ≠ 0 := by
      intro h
      have h0 := congrArg (fun p => coeff p 0) h
      have h2 := congrArg (fun p => coeff p 2) h
      simp at h0 h2
      rcases D.hodge_ne with h' | h'
      · exact h' h0
      · exact h' h2
    have hQ := (mul_eq_zero.mp hQ0).resolve_left hw2
    have hP : pull D.rho D.xA ≠ 0 := fun h => D.xA_ne_zero (D.form_zero hon (by simp) h)
    exact D.conic_false hon D.pull_rho_xB hP D.rho_P_deg (pull_natDegree_le D.rho_natDegree _) hQ

end CuspCore

end OctonionRank
