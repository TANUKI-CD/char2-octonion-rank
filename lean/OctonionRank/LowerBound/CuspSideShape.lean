import OctonionRank.LowerBound.CuspSideNormal

/-! The computation modulo `t⁴`, which determines the cuspidal side form.

In the normalized basis, `g₁ = X² g₀` forces `g₀ = e₀₀ B + e₀₁ X²`, and `ℓ₁ = X ℓ₀` forces
`ℓ₀ = X² h` with `deg h ≤ 1`.  The constant and quadratic coefficients of
`g₂ ℓ₀² + g₀ ℓ₂² = γ P` give `e₀₀ ℓ₂(0)² = γ P(0)` and
`ℓ₂(0)² (κ² e₀₀ + e₀₁) = γ P₂`, so `e₀₀ ≠ 0`, `ℓ₂(0) ≠ 0`, and
`e₀₁ / e₀₀ = P₂ / P₀ - κ²`, which depends only on the cusp frame.  Scaling `ξ₀, ξ₁` by
`1 / e₀₀` gives the cuspidal side form with `μ = P₂ / P₀ - κ²`. -/

namespace OctonionRank

open Module Polynomial

variable {F : Type*} [Field F]

theorem cuspPoly_coeff_three (κ : F) (e : Vec 4 F) : (cuspPoly κ e).coeff 3 = e 2 := by
  simp [cuspPoly, coeff_X_pow, coeff_C_mul, mul_add]

theorem cuspPoly_coeff_four (κ : F) (e : Vec 4 F) : (cuspPoly κ e).coeff 4 = e 3 := by
  simp [cuspPoly, coeff_X_pow, coeff_C_mul, mul_add]

theorem cuspPoly_coeff_high (κ : F) (e : Vec 4 F) {n : ℕ} (hn : 5 ≤ n) :
    (cuspPoly κ e).coeff n = 0 :=
  coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (cuspPoly_natDegree κ e) (by omega))

theorem cuspSide_coeff_two_mul (p q : F[X]) :
    (p * q).coeff 2 = p.coeff 0 * q.coeff 2 + p.coeff 1 * q.coeff 1 + p.coeff 2 * q.coeff 0 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ]

theorem cuspSide_coeff_X_pow_mul_lt (p : F[X]) {k n : ℕ} (h : n < k) : (X ^ k * p).coeff n = 0 := by
  rw [mul_comm, coeff_mul_X_pow', ite_eq_right (by omega)]

theorem cuspSide_coeff_X_pow_mul (p : F[X]) {k n : ℕ} (h : k ≤ n) :
    (X ^ k * p).coeff n = p.coeff (n - k) := by
  rw [mul_comm, coeff_mul_X_pow', ite_eq_left h]

/-- The `μ` of the cuspidal normal form: `P₂ / P₀ - κ²`. -/
noncomputable def cuspMu [CharP F 2] [IsAlgClosed F] {P : RegularPairedData F} (Q : CuspFrame P) :
    F := (cuspP Q).coeff 2 / (cuspP Q).coeff 0 - Q.κ ^ 2

variable [CharP F 2] [IsAlgClosed F] {P : RegularPairedData F} {Q : CuspFrame P}
  {x y : Fin 10 → Vec 4 F} {a : Vec 4 F}

namespace CuspSideData

/-- Raw data in final polynomial shape give a cuspidal side form. -/
theorem toForm (T : CuspSideData Q x y a) (μ : F) (h : F[X]) (hdeg : h.natDegree ≤ 1)
    (hG0 : T.G 0 = cuspC Q.κ μ) (hG1 : T.G 1 = X ^ 2 * cuspC Q.κ μ) (hL0 : T.L 0 = X ^ 2 * h)
    (hL1 : T.L 1 = X ^ 3 * h) (hd : T.d 2 0 ≠ 0) : Nonempty (CuspSideForm Q x y a μ) := by
  have hg : ∀ i, cuspG Q.κ μ (T.e 2) i = T.G i := by
    intro i; fin_cases i
    exacts [hG0.symm, hG1.symm, rfl]
  have hl : ∀ i, cuspL Q.κ h (T.d 2) i = T.L i := by
    intro i; fin_cases i
    exacts [hL0.symm, hL1.symm, rfl]
  exact ⟨⟨T.ξ, T.χ, T.indep, T.perp, T.unit, T.e 2, T.d 2, h, hdeg, hd,
    fun t i j => by rw [hg i, hg j]; exact T.gram t i j,
    fun t i => by rw [hl i]; exact T.polar t i⟩⟩

/-- The computation modulo `X⁴` and the final scaling. -/
theorem normal_toForm (S : CuspSideData Q x y a) (hG1 : S.G 1 = X ^ 2 * S.G 0)
    (hL1 : S.L 1 = X * S.L 0) {γ : F} (hγ : γ ≠ 0)
    (hW : S.G 2 * S.L 0 ^ 2 + S.G 0 * S.L 2 ^ 2 = cuspP Q * C γ) :
    Nonempty (CuspSideForm Q x y a (cuspMu Q)) := by
  -- shape of g₀
  have cG : ∀ n, 2 ≤ n → (S.G 1).coeff n = (S.G 0).coeff (n - 2) := fun n hn => by
    rw [hG1, cuspSide_coeff_X_pow_mul _ hn]
  have e02 : S.e 0 2 = 0 := by
    have := cG 5 (by norm_num)
    rw [CuspSideData.G, CuspSideData.G, cuspPoly_coeff_high _ _ (by norm_num)] at this
    rw [← cuspPoly_coeff_three Q.κ (S.e 0)]; exact this.symm
  have e03 : S.e 0 3 = 0 := by
    have := cG 6 (by norm_num)
    rw [CuspSideData.G, CuspSideData.G, cuspPoly_coeff_high _ _ (by norm_num)] at this
    rw [← cuspPoly_coeff_four Q.κ (S.e 0)]; exact this.symm
  have hG0 : S.G 0 = C (S.e 0 0) * (1 + C Q.κ * X) + C (S.e 0 1) * X ^ 2 := by
    rw [CuspSideData.G, cuspPoly, e02, e03]; simp
  -- shape of ℓ₀
  have cL : ∀ n, (S.L 1).coeff (n + 1) = (S.L 0).coeff n := fun n => by
    rw [hL1, coeff_X_mul]
  have d00 : S.d 0 0 = 0 := by
    have h1 := cL 0
    have h0 : (S.L 1).coeff 0 = 0 := by rw [hL1, coeff_X_mul_zero]
    rw [CuspSideData.L, cuspPoly_coeff_zero] at h0
    rw [CuspSideData.L, CuspSideData.L, cuspPoly_coeff_one, cuspPoly_coeff_zero, h0,
      mul_zero] at h1
    exact h1.symm
  have d03 : S.d 0 3 = 0 := by
    have := cL 4
    rw [CuspSideData.L, CuspSideData.L, cuspPoly_coeff_high _ _ (by norm_num)] at this
    rw [← cuspPoly_coeff_four Q.κ (S.d 0)]; exact this.symm
  set h₀ : F[X] := C (S.d 0 2) * X + C (S.d 0 1) with hh₀
  have hL0 : S.L 0 = X ^ 2 * h₀ := by
    rw [CuspSideData.L, cuspPoly, d00, d03, hh₀]; simp; ring
  -- coefficients of the wedge equation
  have hlow : ∀ n, n < 4 → (S.G 2 * S.L 0 ^ 2).coeff n = 0 := by
    intro n hn
    rw [hL0, show S.G 2 * (X ^ 2 * h₀) ^ 2 = X ^ 4 * (S.G 2 * h₀ ^ 2) by ring,
      cuspSide_coeff_X_pow_mul_lt _ hn]
  have hsq0 : (S.L 2 ^ 2).coeff 0 = (S.d 2 0) ^ 2 := by
    have := cuspSide_sq_coeff_even (S.L 2) 0
    rw [show (S.L 2).coeff 0 = S.d 2 0 from cuspPoly_coeff_zero _ _] at this
    simpa using this
  have hsq1 : (S.L 2 ^ 2).coeff 1 = 0 := by
    simpa using cuspSide_sq_coeff_odd (S.L 2) 0
  have hsq2 : (S.L 2 ^ 2).coeff 2 = (Q.κ * S.d 2 0) ^ 2 := by
    have := cuspSide_sq_coeff_even (S.L 2) 1
    rw [show (S.L 2).coeff 1 = Q.κ * S.d 2 0 from cuspPoly_coeff_one _ _] at this
    simpa using this
  have hG00 : (S.G 0).coeff 0 = S.e 0 0 := by rw [CuspSideData.G, cuspPoly_coeff_zero]
  have hG01 : (S.G 0).coeff 1 = Q.κ * S.e 0 0 := by rw [CuspSideData.G, cuspPoly_coeff_one]
  have hG02 : (S.G 0).coeff 2 = S.e 0 1 := by rw [CuspSideData.G, cuspPoly_coeff_two]
  have E0 : S.e 0 0 * S.d 2 0 ^ 2 = (cuspP Q).coeff 0 * γ := by
    have := congrArg (fun p => p.coeff 0) hW
    rw [coeff_mul_C, coeff_add, hlow 0 (by norm_num), mul_coeff_zero, hG00, hsq0,
      zero_add] at this
    exact this
  have E2 : S.e 0 0 * (Q.κ * S.d 2 0) ^ 2 + S.e 0 1 * S.d 2 0 ^ 2 = (cuspP Q).coeff 2 * γ := by
    have := congrArg (fun p => p.coeff 2) hW
    rw [coeff_mul_C, coeff_add, hlow 2 (by norm_num), cuspSide_coeff_two_mul, hG00, hG01,
      hG02, hsq0, hsq1, hsq2, zero_add, mul_zero, add_zero] at this
    exact this
  have hP0 := cuspP_coeff_zero_ne Q
  have hne : S.e 0 0 * S.d 2 0 ^ 2 ≠ 0 := by rw [E0]; exact mul_ne_zero hP0 hγ
  have he00 : S.e 0 0 ≠ 0 := left_ne_zero_of_mul hne
  have hd20 : S.d 2 0 ≠ 0 := fun h => hne (by rw [h]; ring)
  have hμ : S.e 0 1 = S.e 0 0 * cuspMu Q := by
    have h1 : S.d 2 0 ^ 2 * ((Q.κ ^ 2 * S.e 0 0 + S.e 0 1) * (cuspP Q).coeff 0 -
        (cuspP Q).coeff 2 * S.e 0 0) = 0 := by
      linear_combination (cuspP Q).coeff 0 * E2 - (cuspP Q).coeff 2 * E0
    have h2 := (mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 hd20)
    rw [cuspMu]
    field_simp
    linear_combination h2
  -- final scaling
  obtain ⟨σ, hσ⟩ := IsAlgClosed.exists_pow_nat_eq (S.e 0 0)⁻¹ (by norm_num : 0 < 2)
  set sc := (S.e 0 0)⁻¹ with hsc
  have hsc0 : sc ≠ 0 := inv_ne_zero he00
  let M : Fin 3 → Fin 3 → F := ![![sc, 0, 0], ![0, sc, 0], ![0, 0, 1]]
  let N : Fin 3 → Fin 3 → F := ![![σ, 0, 0], ![0, σ, 0], ![0, 0, 1]]
  have hN : ∀ i k, N i k ^ 2 = M i k := by
    intro i k
    fin_cases i <;> fin_cases k <;> simp [N, M, hσ]
  have hM : LinearIndependent F M := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 := congrFun hg 0
    have h1 := congrFun hg 1
    have h2 := congrFun hg 2
    simp [M, Fin.sum_univ_three] at h0 h1 h2
    fin_cases i
    · exact h0.resolve_right hsc0
    · exact h1.resolve_right hsc0
    · exact h2
  set T := S.change M N hN hM
  have hTG : ∀ i, T.G i = ∑ k, C (M i k) * S.G k := S.change_G M N hN hM
  have hTL : ∀ i, T.L i = ∑ k, C (N i k) * S.L k := fun i => by
    simp only [T, CuspSideData.L, change_d]
    rw [cuspPoly_sum]
  have hs1 : C sc * C (S.e 0 0) = (1 : F[X]) := by rw [← C_mul, hsc, inv_mul_cancel₀ he00, C_1]
  have hsμ : C sc * C (S.e 0 1) = C (cuspMu Q) := by
    rw [← C_mul, hμ, hsc, ← mul_assoc, inv_mul_cancel₀ he00, one_mul]
  have hT0 : T.G 0 = cuspC Q.κ (cuspMu Q) := by
    rw [hTG]
    simp only [Fin.sum_univ_three, M, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, C_0, zero_mul, add_zero, hG0,
      cuspC]
    linear_combination (1 + C Q.κ * X) * hs1 + X ^ 2 * hsμ
  have hT1 : T.G 1 = X ^ 2 * cuspC Q.κ (cuspMu Q) := by
    rw [hTG]
    simp only [Fin.sum_univ_three, M, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, C_0, zero_mul, add_zero,
      zero_add, hG1, hG0, cuspC]
    linear_combination X ^ 2 * (1 + C Q.κ * X) * hs1 + X ^ 4 * hsμ
  have hT2 : T.L 0 = X ^ 2 * (C σ * h₀) := by
    rw [hTL]
    simp only [Fin.sum_univ_three, N, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, C_0, zero_mul, add_zero, hL0]
    ring
  have hT3 : T.L 1 = X ^ 3 * (C σ * h₀) := by
    rw [hTL]
    simp only [Fin.sum_univ_three, N, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, C_0, zero_mul, add_zero,
      zero_add, hL1, hL0]
    ring
  have hTd : T.d 2 0 = S.d 2 0 := by
    simp [T, change_d, N, Fin.sum_univ_three]
  have hdeg : (C σ * h₀).natDegree ≤ 1 := by
    rw [hh₀]
    exact (natDegree_C_mul_le _ _).trans natDegree_linear_le
  exact T.toForm (cuspMu Q) (C σ * h₀) hdeg hT0 hT1 hT2 hT3 (by rw [hTd]; exact hd20)

end CuspSideData

end OctonionRank
