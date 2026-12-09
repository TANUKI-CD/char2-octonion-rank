import OctonionRank.LowerBound.RegularTenFlatCuspLocal
import OctonionRank.LowerBound.SixLabelPolynomialContradiction
import OctonionRank.LowerBound.RegularTenFlatExclusion

/-! The terminal argument of the common-factor branch: two
cuspidal side forms with a common `μ` are contradictory.  Consequently
`RegularTenFlatCuspSideForms F → RegularTenFlatNoCommonFactorPair F`. -/

namespace OctonionRank

open Module Polynomial

variable {F : Type*} [Field F]

/-- A square root in an algebraically closed field. -/
noncomputable def fsqrt [IsAlgClosed F] (z : F) : F :=
  Classical.choose (IsAlgClosed.exists_pow_nat_eq z (by norm_num : 0 < 2))

theorem fsqrt_sq [IsAlgClosed F] (z : F) : fsqrt z ^ 2 = z :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq z (by norm_num : 0 < 2))

theorem coeff_one_mul' (p q : F[X]) :
    (p * q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := by
  have h : Finset.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} := by decide
  rw [coeff_mul, h, Finset.sum_insert (by decide), Finset.sum_singleton]

theorem dot_lin2 (φ u w : Vec 4 F) (c d : F) :
    dot φ (c • u + d • w) = c * dot φ u + d * dot φ w := by
  simp only [dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring

theorem cuspC_coeff_zero (κ μ : F) : (cuspC κ μ).coeff 0 = 1 := by
  simp [cuspC, coeff_X_pow, coeff_X, coeff_one]

theorem cuspC_coeff_one (κ μ : F) : (cuspC κ μ).coeff 1 = κ := by
  simp [cuspC, coeff_X_pow, coeff_X, coeff_one]

theorem cuspC_natDegree (κ μ : F) : (cuspC κ μ).natDegree ≤ 2 := by
  unfold cuspC; compute_degree

theorem coeff_one_cuspC_mul_cuspPoly [CharP F 2] (κ μ : F) (e : Vec 4 F) :
    (cuspC κ μ * cuspPoly κ e).coeff 1 = 0 := by
  rw [coeff_one_mul', cuspC_coeff_zero, cuspC_coeff_one, cuspPoly_coeff_zero,
    cuspPoly_coeff_one]
  linear_combination (κ * e 0) * (CharP.cast_eq_zero F 2)

/-- Relation-orthogonality of a mixed block entry. -/
theorem mixed_rel [CharP F 2] (P : RegularPairedData F) {ξ : Fin 3 → Vec 4 F} {η₀ η₁ : Vec 4 F}
    (B : CuspBasis ξ η₀ η₁) (p r p' r' : Fin 4)
    (hdet : ∀ α β : Vec 4 F, (Matrix.of ![α, β, Pi.single p 1, Pi.single r 1]).det =
      α p' * β r' + α r' * β p') (w : Vec 6 F) :
    ∑ t, (dot (B.v p) (P.x' t) * dot (B.v r) (P.y' t) +
      B.D * (dot (B.θ p') (P.x t) * dot (B.θ r') (P.y t))) * dot (P.α t) w = 0 := by
  have hm := P.minusSide.bil_A w (B.v p) (B.v r)
  have hp := P.plusSide.bil_A w (B.θ p') (B.θ r')
  change bil (zornAltMinus w) _ _ = ∑ t, dot (P.α t) w * (dot _ (P.x' t) * dot _ (P.y' t)) at hm
  change bil (zornAltPlus w) _ _ = ∑ t, dot (P.α t) w * (dot _ (P.x t) * dot _ (P.y t)) at hp
  have hmix := B.mixed (zornAltPlus_isAlt w) p r p' r' hdet
  rw [← zornAltMinus_eq_hodge] at hmix
  have : ∑ t, (dot (B.v p) (P.x' t) * dot (B.v r) (P.y' t) +
      B.D * (dot (B.θ p') (P.x t) * dot (B.θ r') (P.y t))) * dot (P.α t) w =
      bil (zornAltMinus w) (B.v p) (B.v r) + B.D * bil (zornAltPlus w) (B.θ p') (B.θ r') := by
    rw [hm, hp, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [this, hmix]
  linear_combination (B.D * bil (zornAltPlus w) (B.θ p') (B.θ r')) * (CharP.cast_eq_zero F 2)

section

variable [CharP F 2] [IsAlgClosed F]

/-- Two cuspidal side forms with a common `μ` are contradictory. -/
theorem cusp_terminal {P : RegularPairedData F} (Q : CuspFrame P) {a b : Vec 4 F} {μ : F}
    (Sp : CuspSideForm Q P.x P.y a μ) (Sm : CuspSideForm Q P.x' P.y' b μ) (ha : a ≠ 0)
    (hx : ∀ t, P.x t ≠ 0) (hy' : ∀ t, P.y' t ≠ 0) : False := by
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have h00 : dot (Sp.ξ 0) (Sm.ξ 0) = 0 := cusp_link_perp Sp Sm 0 0
  have h01 : dot (Sp.ξ 0) (Sm.ξ 1) = 0 := cusp_link_perp Sp Sm 0 1
  have h10 : dot (Sp.ξ 1) (Sm.ξ 0) = 0 := cusp_link_perp Sp Sm 1 0
  have h11 : dot (Sp.ξ 1) (Sm.ξ 1) = 0 := cusp_link_perp Sp Sm 1 1
  have hη : LinearIndependent F ![Sm.ξ 0, Sm.ξ 1] := by
    have := Sm.indep.comp ![0, 1] (by intro p q h; fin_cases p <;> fin_cases q <;> simp_all)
    convert this using 1; ext k; fin_cases k <;> rfl
  obtain ⟨B⟩ := exists_cuspBasis Sp.indep hη h00 h01 h10 h11
  have tv := B.dual
  have ξ0v2 : dot (Sp.ξ 0) (B.v 2) = 1 := by rw [← B.θ2, tv]; simp
  have ξ0v3 : dot (Sp.ξ 0) (B.v 3) = 0 := by rw [← B.θ2, tv]; simp
  have ξ1v2 : dot (Sp.ξ 1) (B.v 2) = 0 := by rw [← B.θ3, tv]; simp
  have ξ1v3 : dot (Sp.ξ 1) (B.v 3) = 1 := by rw [← B.θ3, tv]; simp
  have θ0η0 : dot (B.θ 0) (Sm.ξ 0) = 1 := by
    have h := tv 0 0; rw [B.v0] at h; simpa using h
  have θ0η1 : dot (B.θ 0) (Sm.ξ 1) = 0 := by
    have h := tv 0 1; rw [B.v1] at h; simpa using h
  have θ1η0 : dot (B.θ 1) (Sm.ξ 0) = 0 := by
    have h := tv 1 0; rw [B.v0] at h; simpa using h
  have θ1η1 : dot (B.θ 1) (Sm.ξ 1) = 1 := by
    have h := tv 1 1; rw [B.v1] at h; simpa using h
  have θ0v2 : dot (B.θ 0) (B.v 2) = 0 := by rw [tv]; simp
  have θ0v3 : dot (B.θ 0) (B.v 3) = 0 := by rw [tv]; simp
  have θ1v2 : dot (B.θ 1) (B.v 2) = 0 := by rw [tv]; simp
  have θ1v3 : dot (B.θ 1) (B.v 3) = 0 := by rw [tv]; simp
  -- the vector `e`
  have hξ2 : Sp.ξ 2 = ∑ k, dot (B.v k) (Sp.ξ 2) • B.θ k :=
    dual_expand B.θ B.v (fun i j => by
      rw [dot_comm', B.dual j i]
      rcases eq_or_ne i j with h | h
      · simp [h]
      · simp [h, h.symm]) (Sp.ξ 2)
  obtain ⟨c0, c1, hce⟩ : ∃ c0 c1 : F, dot (Sp.ξ 2) (c0 • Sm.ξ 0 + c1 • Sm.ξ 1) = 1 := by
    by_cases hs0 : dot (Sp.ξ 2) (Sm.ξ 0) = 0
    · by_cases hs1 : dot (Sp.ξ 2) (Sm.ξ 1) = 0
      · exfalso
        apply Sp.indep.ne_zero 2
        rw [hξ2, Fin.sum_univ_four, dot_comm' (B.v 0), dot_comm' (B.v 1), dot_comm' (B.v 2),
          dot_comm' (B.v 3), B.ξ2f0, B.ξ2f1, B.v0, B.v1, hs0, hs1]
        simp
      · exact ⟨0, (dot (Sp.ξ 2) (Sm.ξ 1))⁻¹, by
          rw [dot_lin2, zero_mul, zero_add, inv_mul_cancel₀ hs1]⟩
    · exact ⟨(dot (Sp.ξ 2) (Sm.ξ 0))⁻¹, 0, by
        rw [dot_lin2, zero_mul, add_zero, inv_mul_cancel₀ hs0]⟩
  obtain ⟨e, he⟩ : ∃ e : Vec 4 F, e = c0 • Sm.ξ 0 + c1 • Sm.ξ 1 := ⟨_, rfl⟩
  have he0 : dot (Sp.ξ 0) e = 0 := by rw [he, dot_lin2, h00, h01]; ring
  have he1 : dot (Sp.ξ 1) e = 0 := by rw [he, dot_lin2, h10, h11]; ring
  have he2 : dot (Sp.ξ 2) e = 1 := by rw [he]; exact hce
  have hθe0 : dot (B.θ 0) e = c0 := by rw [he, dot_lin2, θ0η0, θ0η1]; ring
  have hθe1 : dot (B.θ 1) e = c1 := by rw [he, dot_lin2, θ1η0, θ1η1]; ring
  -- the vector `a` in the plane of `η₀, η₁`
  set a0 := dot (B.θ 0) a with ha0
  set a1 := dot (B.θ 1) a with ha1
  have ha_exp : a = a0 • Sm.ξ 0 + a1 • Sm.ξ 1 := by
    have := B.expand a
    rw [Fin.sum_univ_four, B.θ2, B.θ3, Sp.perp 0, Sp.perp 1, zero_smul, zero_smul, add_zero,
      add_zero, B.v0, B.v1] at this
    exact this
  have hdet : a0 * c1 + a1 * c0 ≠ 0 := by
    intro hd
    have hs : a0 * dot (Sp.ξ 2) (Sm.ξ 0) + a1 * dot (Sp.ξ 2) (Sm.ξ 1) = 0 := by
      have := (congrArg (dot (Sp.ξ 2)) ha_exp).symm.trans (Sp.perp 2)
      rw [dot_lin2] at this; exact this
    have hce' := hce
    rw [dot_lin2] at hce'
    have ha0z : a0 = 0 := by
      linear_combination (-a0) * hce' + c0 * hs + dot (Sp.ξ 2) (Sm.ξ 1) * hd -
        (a1 * c0 * dot (Sp.ξ 2) (Sm.ξ 1)) * h2
    have ha1z : a1 = 0 := by
      linear_combination (-a1) * hce' + c1 * hs + dot (Sp.ξ 2) (Sm.ξ 0) * hd -
        (a0 * c1 * dot (Sp.ξ 2) (Sm.ξ 0)) * h2
    apply ha
    rw [ha_exp, ha0z, ha1z]; simp
  -- the covector `ζ`
  have hw : LinearIndependent F ![a, e, B.v 2, B.v 3] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have E0 := congrArg (dot (Sp.ξ 0)) hc
    have E1 := congrArg (dot (Sp.ξ 1)) hc
    have E2 := congrArg (dot (Sp.ξ 2)) hc
    rw [dot_sum_smul, Fin.sum_univ_four] at E0 E1 E2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at E0 E1 E2
    rw [Sp.perp 0, he0, ξ0v2, ξ0v3] at E0
    rw [Sp.perp 1, he1, ξ1v2, ξ1v3] at E1
    rw [Sp.perp 2, he2, B.ξ2f0, B.ξ2f1] at E2
    have c2 : c 2 = 0 := by simpa [dot] using E0
    have c3 : c 3 = 0 := by simpa [dot] using E1
    have c1' : c 1 = 0 := by simpa [dot] using E2
    have c0' : c 0 = 0 := by
      have := hc
      rw [Fin.sum_univ_four] at this
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, c1', c2, c3, zero_smul,
        add_zero] at this
      exact (smul_eq_zero.mp this).resolve_right ha
    intro i; fin_cases i
    exacts [c0', c1', c2, c3]
  obtain ⟨ζ, hζ⟩ := exists_vec_of_values_n hw ![1, 0, 0, 0]
  have ζa : dot ζ a = 1 := by rw [dot_comm']; simpa using hζ 0
  have ζe : dot ζ e = 0 := by rw [dot_comm']; simpa using hζ 1
  have ζv2 : dot ζ (B.v 2) = 0 := by rw [dot_comm']; simpa using hζ 2
  have ζv3 : dot ζ (B.v 3) = 0 := by rw [dot_comm']; simpa using hζ 3
  have hdec : ∀ ω u : Vec 4 F, dot ω u = dot ζ u * dot ω a + dot (Sp.ξ 2) u * dot ω e +
      dot (Sp.ξ 0) u * dot ω (B.v 2) + dot (Sp.ξ 1) u * dot ω (B.v 3) := by
    intro ω u
    have hexp := dual_expand ![a, e, B.v 2, B.v 3] ![ζ, Sp.ξ 2, Sp.ξ 0, Sp.ξ 1] (by
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [ζa, ζe, ζv2, ζv3, Sp.perp 2, he2, B.ξ2f0, B.ξ2f1, Sp.perp 0, he0, ξ0v2, ξ0v3,
          Sp.perp 1, he1, ξ1v2, ξ1v3]) u
    conv_lhs => rw [hexp]
    rw [dot_sum_smul, Fin.sum_univ_four]
    simp
  -- relation-orthogonal polynomials
  obtain ⟨qa, hqa⟩ := Q.rel_poly _ (mixed_rel P B 1 3 0 2 det_units_13)
  obtain ⟨qb, hqb⟩ := Q.rel_poly _ (mixed_rel P B 0 3 1 2 det_units_03)
  obtain ⟨qc, hqc⟩ := Q.rel_poly _ (mixed_rel P B 1 2 0 3 det_units_12)
  obtain ⟨qd, hqd⟩ := Q.rel_poly _ (mixed_rel P B 0 2 1 3 det_units_02)
  obtain ⟨qz, hqz⟩ := Q.rel_poly (fun t => dot ζ (P.x t) * dot ζ (P.y t)) (fun w => by
    have hb := P.plusSide.bil_A w ζ ζ
    change bil (zornAltPlus w) _ _ = _ at hb
    rw [← bil_alt_self (zornAltPlus_isAlt w) ζ, hb]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _)
  -- row and column proportionality
  have col : ∀ t, dot (B.v 1) (P.x' t) = Q.τ t ^ 2 * dot (B.v 0) (P.x' t) := by
    intro t
    rw [B.v1, B.v0]
    exact cusp_row Sm.indep Sm.perp Sm.unit (hy' t) (Q.lam t) (Q.τ t)
      (fun i => (cuspG Q.κ μ Sm.eU i).eval (Q.τ t)) (fun i => (cuspL Q.κ Sm.h Sm.eL i).eval (Q.τ t))
      (by simp only [cuspG_one, cuspG_zero, eval_mul, eval_pow, eval_X])
      (by simp only [cuspL_one, cuspL_zero, eval_mul, eval_pow, eval_X]; ring)
      (fun i j => by rw [mul_comm, Sm.gram t j i]; ring)
      (fun i => by rw [← Sm.polar t i]; ring)
  have row : ∀ t, dot (Sp.ξ 1) (P.y t) = Q.τ t ^ 2 * dot (Sp.ξ 0) (P.y t) := by
    intro t
    exact cusp_row Sp.indep Sp.perp Sp.unit (hx t) (Q.lam t) (Q.τ t)
      (fun i => (cuspG Q.κ μ Sp.eU i).eval (Q.τ t)) (fun i => (cuspL Q.κ Sp.h Sp.eL i).eval (Q.τ t))
      (by simp only [cuspG_one, cuspG_zero, eval_mul, eval_pow, eval_X])
      (by simp only [cuspL_one, cuspL_zero, eval_mul, eval_pow, eval_X]; ring)
      (fun i j => Sp.gram t i j) (fun i => Sp.polar t i)
  -- the polynomial `F`
  let Fp : F[X] := cuspPoly Q.κ qa + X * cuspPoly Q.κ qb
  have hFt : ∀ t, Q.lam t ^ 2 * (Fp.eval (Q.τ t)) ^ 2 =
      B.D * (dot (B.θ 0) (P.x t) + Q.τ t ^ 2 * dot (B.θ 1) (P.x t)) * dot (Sp.ξ 0) (P.y t) := by
    intro t
    have A1 := hqa t
    have A2 := hqb t
    have hc := col t
    rw [B.θ2] at A1 A2
    simp only [Fp, eval_add, eval_mul, eval_X]
    linear_combination (-1 : F) * A1 - Q.τ t ^ 2 * A2 + dot (B.v 3) (P.y' t) * hc +
      (Q.lam t ^ 2 * Q.τ t * (cuspPoly Q.κ qa).eval (Q.τ t) * (cuspPoly Q.κ qb).eval (Q.τ t) +
        Q.τ t ^ 2 * dot (B.v 0) (P.x' t) * dot (B.v 3) (P.y' t)) * h2
  let Rp : F[X] := cuspPoly Q.κ qc + X * cuspPoly Q.κ qd + X * Fp
  have hR : ∀ t, Rp.eval (Q.τ t) = 0 := by
    intro t
    have C1 := hqc t
    have C2 := hqd t
    have hc := col t
    have hr := row t
    have hF := hFt t
    rw [B.θ3] at C1 C2
    have hsq : ((cuspPoly Q.κ qc).eval (Q.τ t) + Q.τ t * (cuspPoly Q.κ qd).eval (Q.τ t)) ^ 2 =
        (Q.τ t * Fp.eval (Q.τ t)) ^ 2 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 (Q.lam_ne_zero t))
      rw [hr] at C1 C2
      linear_combination (-1 : F) * C1 - Q.τ t ^ 2 * C2 + dot (B.v 2) (P.y' t) * hc + Q.τ t ^ 2 * hF +
        (Q.lam t ^ 2 * Q.τ t * (cuspPoly Q.κ qc).eval (Q.τ t) * (cuspPoly Q.κ qd).eval (Q.τ t) -
          Q.lam t ^ 2 * Q.τ t ^ 2 * Fp.eval (Q.τ t) ^ 2 +
          B.D * Q.τ t ^ 2 * (dot (B.θ 0) (P.x t) + Q.τ t ^ 2 * dot (B.θ 1) (P.x t)) *
            dot (Sp.ξ 0) (P.y t) +
          Q.τ t ^ 2 * dot (B.v 0) (P.x' t) * dot (B.v 2) (P.y' t)) * h2
    have := eq_of_sq_eq_sq_char_two hsq
    simp only [Rp, eval_add, eval_mul, eval_X]
    linear_combination this + (Q.τ t * Fp.eval (Q.τ t)) * h2
  have hRdeg : Rp.natDegree < 10 := by
    have h4 := cuspPoly_natDegree Q.κ qa
    have h4' := cuspPoly_natDegree Q.κ qb
    have h4c := cuspPoly_natDegree Q.κ qc
    have h4d := cuspPoly_natDegree Q.κ qd
    have hX : (X : F[X]).natDegree ≤ 1 := natDegree_X_le
    have hF : Fp.natDegree ≤ 5 :=
      natDegree_add_le_of_degree_le (by omega) (natDegree_mul_le_of_le hX h4' |>.trans (by omega))
    have : Rp.natDegree ≤ 6 :=
      natDegree_add_le_of_degree_le
        (natDegree_add_le_of_degree_le (by omega) (natDegree_mul_le_of_le hX h4d |>.trans (by omega)))
        (natDegree_mul_le_of_le hX hF |>.trans (by omega))
    omega
  have hR0 : Rp = 0 := poly_eq_zero_of_ten Q.inj Rp hRdeg hR
  have hFdeg : Fp.natDegree ≤ 4 := by
    have hXF : X * Fp = cuspPoly Q.κ qc + X * cuspPoly Q.κ qd := by
      have : X * Fp = -(cuspPoly Q.κ qc + X * cuspPoly Q.κ qd) := by
        rw [eq_neg_iff_add_eq_zero, add_comm]; exact hR0
      rw [this, CharTwo.neg_eq]
    by_cases hF0 : Fp = 0
    · rw [hF0]; simp
    · have h5 : (X * Fp).natDegree ≤ 5 := by
        rw [hXF]
        exact natDegree_add_le_of_degree_le (cuspPoly_natDegree Q.κ qc |>.trans (by omega))
          (natDegree_mul_le_of_le natDegree_X_le (cuspPoly_natDegree Q.κ qd) |>.trans (by omega))
      rw [natDegree_X_mul hF0] at h5
      omega
  -- the linear polynomials `G` and `A`
  let Gp : F[X] := Polynomial.C (fsqrt (B.D * c0)) + Polynomial.C (fsqrt (B.D * c1)) * X
  let Ap : F[X] := Polynomial.C (fsqrt (B.D * a0)) + Polynomial.C (fsqrt (B.D * a1)) * X
  have hGe : ∀ τ : F, (Gp.eval τ) ^ 2 = B.D * (c0 + τ ^ 2 * c1) := by
    intro τ; simp only [Gp, eval_add, eval_mul, eval_C, eval_X]
    linear_combination fsqrt_sq (B.D * c0) + τ ^ 2 * fsqrt_sq (B.D * c1) +
      (fsqrt (B.D * c0) * fsqrt (B.D * c1) * τ) * h2
  have hAe : ∀ τ : F, (Ap.eval τ) ^ 2 = B.D * (a0 + τ ^ 2 * a1) := by
    intro τ; simp only [Ap, eval_add, eval_mul, eval_C, eval_X]
    linear_combination fsqrt_sq (B.D * a0) + τ ^ 2 * fsqrt_sq (B.D * a1) +
      (fsqrt (B.D * a0) * fsqrt (B.D * a1) * τ) * h2
  have hGdeg : Gp.natDegree ≤ 1 := by simp only [Gp]; compute_degree
  have hAdeg : Ap.natDegree ≤ 1 := by simp only [Ap]; compute_degree
  have hAG : (Ap * Gp).coeff 1 ≠ 0 := by
    rw [coeff_one_mul']
    have e1 : Ap.coeff 0 = fsqrt (B.D * a0) := by simp [Ap]
    have e2 : Ap.coeff 1 = fsqrt (B.D * a1) := by simp [Ap]
    have e3 : Gp.coeff 0 = fsqrt (B.D * c0) := by simp [Gp]
    have e4 : Gp.coeff 1 = fsqrt (B.D * c1) := by simp [Gp]
    rw [e1, e2, e3, e4]
    intro hS
    apply mul_ne_zero (pow_ne_zero 2 B.D_ne_zero) hdet
    linear_combination (fsqrt (B.D * a0) * fsqrt (B.D * c1) + fsqrt (B.D * a1) * fsqrt (B.D * c0)) * hS
      - fsqrt (B.D * c1) ^ 2 * fsqrt_sq (B.D * a0) - (B.D * a0) * fsqrt_sq (B.D * c1)
      - fsqrt (B.D * c0) ^ 2 * fsqrt_sq (B.D * a1) - (B.D * a1) * fsqrt_sq (B.D * c0)
      - (fsqrt (B.D * a0) * fsqrt (B.D * c1) * fsqrt (B.D * a1) * fsqrt (B.D * c0)) * h2
  have hCL0 : (cuspC Q.κ μ * cuspPoly Q.κ Sp.eL).coeff 0 ≠ 0 := by
    rw [mul_coeff_zero, cuspC_coeff_zero, cuspPoly_coeff_zero, one_mul]; exact Sp.L0
  classical
  have hCount : 8 < (Finset.univ.image Q.τ).card := by
    rw [Finset.card_image_of_injective _ Q.inj]; simp
  refine six_label_polynomial_contradiction (Finset.univ.image Q.τ) Fp (cuspC Q.κ μ) Gp Ap Sp.h
    (cuspPoly Q.κ Sp.eU) (cuspPoly Q.κ Sp.eL) (cuspPoly Q.κ qz) hCount hFdeg
    (cuspC_natDegree _ _) hGdeg hAdeg Sp.hdeg (cuspPoly_natDegree _ _) (cuspPoly_natDegree _ _)
    (cuspPoly_natDegree _ _) (coeff_one_cuspC_mul_cuspPoly _ _ _)
    (coeff_one_cuspC_mul_cuspPoly _ _ _) (coeff_one_cuspC_mul_cuspPoly _ _ _) hCL0 hAG ?_
  intro τ' hτ'
  obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hτ'
  have gr : ∀ i j, dot (Sp.ξ i) (P.x t) * dot (Sp.ξ j) (P.y t) =
      Q.lam t ^ 2 * ((cuspG Q.κ μ Sp.eU i).eval (Q.τ t) * (cuspG Q.κ μ Sp.eU j).eval (Q.τ t)) :=
    Sp.gram t
  have g00 := gr 0 0
  have g10 := gr 1 0
  have g20 := gr 2 0
  have g01 := gr 0 1
  have g02 := gr 0 2
  simp only [cuspG_zero, cuspG_one, cuspG_two, eval_mul, eval_pow, eval_X] at g00 g10 g20 g01 g02
  have p0 := Sp.polar t 0
  have p2 := Sp.polar t 2
  simp only [cuspL_zero, cuspL_two, eval_mul, eval_pow, eval_X] at p0 p2
  have hK := hdec Sp.χ (P.x t)
  have hK' := hdec Sp.χ (P.y t)
  rw [Sp.unit, mul_one] at hK hK'
  have hT0 := hdec (B.θ 0) (P.x t)
  have hT1 := hdec (B.θ 1) (P.x t)
  rw [hθe0, θ0v2, θ0v3, mul_zero, mul_zero, add_zero, add_zero] at hT0
  rw [hθe1, θ1v2, θ1v3, mul_zero, mul_zero, add_zero, add_zero] at hT1
  have hZ := hqz t
  have hF := hFt t
  by_cases hC : (cuspC Q.κ μ).eval (Q.τ t) = 0
  · left
    refine ⟨hC, ?_⟩
    rw [hC] at g00 g10 g20
    exact cusp_local_zero (Q.lam t) (Q.τ t) (Sp.h.eval (Q.τ t)) (Fp.eval (Q.τ t)) B.D a0 a1 c0 c1
      (dot Sp.χ e) (dot Sp.χ (B.v 2)) (dot Sp.χ (B.v 3))
      (dot (Sp.ξ 0) (P.x t)) (dot (Sp.ξ 1) (P.x t)) (dot (Sp.ξ 2) (P.x t)) (dot ζ (P.x t))
      (dot Sp.χ (P.x t)) (dot (B.θ 0) (P.x t)) (dot (B.θ 1) (P.x t)) (dot (Sp.ξ 0) (P.y t))
      (Q.lam_ne_zero t) (by rw [g00]; ring) (by rw [g10]; ring) (by rw [g20]; ring) p0 hK
      (by rw [hT0]) (by rw [hT1]) hF (Ap.eval (Q.τ t)) (hAe _)
  · right
    obtain ⟨s, s', e1, e2, e3, e4⟩ := cusp_local_nonzero (Q.lam t) (Q.τ t)
      ((cuspC Q.κ μ).eval (Q.τ t)) ((cuspPoly Q.κ Sp.eU).eval (Q.τ t))
      ((cuspPoly Q.κ Sp.eL).eval (Q.τ t)) (Sp.h.eval (Q.τ t)) ((cuspPoly Q.κ qz).eval (Q.τ t))
      (Fp.eval (Q.τ t)) B.D a0 a1 c0 c1
      (dot Sp.χ e) (dot Sp.χ (B.v 2)) (dot Sp.χ (B.v 3))
      (dot (Sp.ξ 0) (P.x t)) (dot (Sp.ξ 1) (P.x t)) (dot (Sp.ξ 2) (P.x t)) (dot ζ (P.x t))
      (dot Sp.χ (P.x t)) (dot (B.θ 0) (P.x t)) (dot (B.θ 1) (P.x t)) (dot (Sp.ξ 0) (P.y t))
      (dot (Sp.ξ 1) (P.y t)) (dot (Sp.ξ 2) (P.y t)) (dot ζ (P.y t)) (dot Sp.χ (P.y t))
      (Q.lam_ne_zero t) hC (by rw [g00]) (by rw [g10]) (by rw [g20]) (by rw [g01])
      (by rw [g02]) p0 p2 hK hK' (by rw [hT0]) (by rw [hT1]) hZ hF
    refine ⟨s, s', e1, e2, ?_, e4⟩
    rw [hGe, hAe]
    exact e3

end

/-- Stage (3) from the cuspidal side forms. -/
theorem regularTenFlat_no_common_factor_pair_of_sideForms [CharP F 2] [IsAlgClosed F]
    (hS : RegularTenFlatCuspSideForms F) : RegularTenFlatNoCommonFactorPair F := by
  intro d T h hP hM
  obtain ⟨Q, a, b, μ, ha, -, ⟨Sp⟩, ⟨Sm⟩⟩ := hS d T h hP hM
  have hfac := regularTenFlat_factors_ne_zero h
  exact cusp_terminal Q Sp Sm ha (fun t => (hfac t).1) (fun t => (hfac t).2.2.2)

/-- Stage (3) from the cusp interface, given the side-form derivation (B1). -/
theorem regularTenFlat_no_common_factor_pair_of_cusp [CharP F 2] [IsAlgClosed F]
    (hB1 : RegularTenFlatCuspidalNormalForm F → RegularTenFlatCuspSideForms F)
    (hC : RegularTenFlatCuspidalNormalForm F) : RegularTenFlatNoCommonFactorPair F :=
  regularTenFlat_no_common_factor_pair_of_sideForms (hB1 hC)

/-- The regular ten-label flat exclusion from stage (2) and the cuspidal side forms. -/
theorem zorn_no_regular_ten_flat_of_no_four_dim_side_of_sideForms [CharP F 2] [IsAlgClosed F]
    (h2 : RegularTenFlatNoFourDimSide F) (hS : RegularTenFlatCuspSideForms F) :
    ZornNoRegularTenFlat F :=
  zorn_no_regular_ten_flat_of_remaining h2 (regularTenFlat_no_common_factor_pair_of_sideForms hS)

end OctonionRank
