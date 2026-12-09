import OctonionRank.LowerBound.CuspQuarticBridgeFields

/-! Assembly of the abstract data `CuspCore` from the bridge input. -/

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

theorem par_scalar1 [CharP F 2] {X₁ X₂ s₀ s₁ μ : F} (hD : s₀ + μ * s₁ ≠ 0)
    (e : s₀ ^ 2 * X₂ + s₁ ^ 2 * X₁ = 0) : X₂ + (s₁ / (s₀ + μ * s₁)) ^ 2 * (X₁ + μ ^ 2 * X₂) = 0 := by
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have e1 : (s₁ / (s₀ + μ * s₁)) ^ 2 * (s₀ + μ * s₁) ^ 2 = s₁ ^ 2 := by
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hD)]
  have key : (s₀ + μ * s₁) ^ 2 * (X₂ + (s₁ / (s₀ + μ * s₁)) ^ 2 * (X₁ + μ ^ 2 * X₂)) = 0 := by
    linear_combination (X₁ + μ ^ 2 * X₂) * e1 + e + (μ * s₀ * s₁ * X₂ + μ ^ 2 * s₁ ^ 2 * X₂) * h2
  exact (mul_eq_zero.mp key).resolve_left (pow_ne_zero 2 hD)

theorem par_scalar2 [CharP F 2] {L₁ L₂ s₀ s₁ μ : F} (hD : s₀ + μ * s₁ ≠ 0)
    (e : s₀ * L₂ + s₁ * L₁ = 0) : L₂ + s₁ / (s₀ + μ * s₁) * (L₁ + μ * L₂) = 0 := by
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have e1 : s₁ / (s₀ + μ * s₁) * (s₀ + μ * s₁) = s₁ := div_mul_cancel₀ _ hD
  have key : (s₀ + μ * s₁) * (L₂ + s₁ / (s₀ + μ * s₁) * (L₁ + μ * L₂)) = 0 := by
    linear_combination (L₁ + μ * L₂) * e1 + e + μ * s₁ * L₂ * h2
  exact (mul_eq_zero.mp key).resolve_left hD

namespace BridgeIn

variable [CharP F 2] [IsAlgClosed F] {P : RegularPairedData F} (B : BridgeIn P)

theorem dot_shift (u v z : Vec 4 F) (c : F) : dot (u + c • v) z = dot u z + c * dot v z := by
  simp only [dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
    Finset.mul_sum, mul_assoc]

theorem dot_smul_left'' (u z : Vec 4 F) (c : F) : dot (c • u) z = c * dot u z := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- The abstract data with the square-root columns of `P`. -/
theorem exists_core (B : BridgeIn P) : ∃ D : CuspCore F, D.r = P.r := by
  classical
  obtain ⟨Fr⟩ := B.exists_frame
  choose s₀ s₁ hs using B.homog Fr
  obtain ⟨μ, hμ⟩ := Infinite.exists_notMem_finset (Finset.univ.image fun t => s₀ t / s₁ t)
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have hden : ∀ t, s₀ t + μ * s₁ t ≠ 0 := by
    intro t h0
    by_cases h1 : s₁ t = 0
    · rw [h1, mul_zero, add_zero] at h0
      rcases (hs t).1 with h | h
      · exact h h0
      · exact h h1
    · apply hμ
      refine Finset.mem_image.mpr ⟨t, Finset.mem_univ _, ?_⟩
      field_simp
      linear_combination h0 - μ * s₁ t * h2
  obtain ⟨c0, hc0⟩ := B.hodge_label Fr.hψ₃
  have hne : Fr.α' ≠ 0 ∨ Fr.β' - Fr.α' * μ ^ 2 ≠ 0 := by
    by_contra h
    push Not at h
    obtain ⟨ha', hb'⟩ := h
    rw [ha', zero_mul, sub_zero] at hb'
    have hq := Fr.hq
    rw [ha', hb', zero_smul, zero_smul, add_zero] at hq
    exact B.hb (B.QP.γ_inj rfl B.ha B.hba hq)
  refine ⟨{
    r := P.r
    four := P.r_four
    xA := B.QM.γ B.a + μ ^ 2 • B.QM.γ Fr.ψ₀
    xB := B.QM.γ Fr.ψ₀
    x3 := B.QP.γ (B.ν Fr.ψ₃)
    y3 := B.QM.γ Fr.ψ₃
    lA := B.QP.ℓ (Fr.φA + μ ^ 2 • Fr.φB)
    lB := B.QP.ℓ Fr.φB
    l3 := B.QP.ℓ (B.ν Fr.ψ₃)
    mA := B.QM.ℓ (B.a + μ ^ 2 • Fr.ψ₀)
    mB := B.QM.ℓ Fr.ψ₀
    m3 := B.QM.ℓ Fr.ψ₃
    c0 := c0
    α := 1
    β := -μ ^ 2
    α' := Fr.α'
    β' := Fr.β' - Fr.α' * μ ^ 2
    τ := fun t => s₁ t / (s₀ t + μ * s₁ t)
    par1 := ?_
    par2 := ?_
    par3 := ?_
    splitP := ?_
    splitM := ?_
    hodge := ?_
    hodge_ne := hne
    conicP := ?_
    conicM := ?_
    indepM := B.indep4 Fr μ
    indepL := ?_
    indepL' := ?_ }, rfl⟩
  · intro t
    obtain ⟨-, e, -, -⟩ := hs t
    rw [dot_shift]
    exact par_scalar1 (hden t) e
  · intro t
    obtain ⟨-, -, e, -⟩ := hs t
    rw [B.QP.ℓ_semi, dot_shift]
    exact par_scalar2 (hden t) e
  · intro t
    obtain ⟨-, -, -, e⟩ := hs t
    rw [B.QM.ℓ_semi, dot_shift]
    exact par_scalar2 (hden t) e
  · intro t
    have e := B.QP.split B.ha B.hcfP (B.φA'_perp Fr μ) (B.ν_perp Fr.ψ₃) t
    rw [B.γP_shift Fr μ] at e
    linear_combination -e
  · intro t
    have e := B.QM.split B.hb B.hcfM (B.ψA'_perp Fr μ) Fr.hψ₃ t
    rw [B.γM_shift Fr μ] at e
    linear_combination -e
  · intro t
    have e := hc0 t
    rw [Fr.hq, dot_shift, dot_smul_left''] at e
    rw [dot_shift]
    linear_combination e
  · intro a₁ b₁ c₁ d₁ e₁ f₁ H
    apply side_no_conic P P.plusSide rfl B.ha B.hcfP B.QP.γ B.QP.hγ
      ![Fr.φA + μ ^ 2 • Fr.φB, Fr.φB, B.ν Fr.ψ₃]
      (fun i => by fin_cases i <;> simp [B.φA'_perp Fr μ, Fr.hφB, B.ν_perp])
      (B.indP_shift Fr μ).linearIndependent
    intro t
    simpa [B.γP_shift Fr μ, Fr.hB] using H t
  · intro a₁ b₁ c₁ d₁ e₁ f₁ H
    apply side_no_conic P P.minusSide rfl B.hb B.hcfM B.QM.γ B.QM.hγ
      ![B.a + μ ^ 2 • Fr.ψ₀, Fr.ψ₀, Fr.ψ₃]
      (fun i => by fin_cases i <;> simp [B.ψA'_perp Fr μ, Fr.hψ₀, Fr.hψ₃])
      (B.indM_shift Fr μ).linearIndependent
    intro t
    simpa [B.γM_shift Fr μ] using H t
  · exact (B.QP.ℓ_indep3 B.ha B.hcfP B.hpolP (B.φA'_perp Fr μ) Fr.hφB (B.ν_perp _)
      (B.indP_shift Fr μ)).linearIndependent
  · exact (B.QM.ℓ_indep3 B.hb B.hcfM B.hpolM (B.ψA'_perp Fr μ) Fr.hψ₀ Fr.hψ₃
      (B.indM_shift Fr μ)).linearIndependent

end BridgeIn

end OctonionRank
