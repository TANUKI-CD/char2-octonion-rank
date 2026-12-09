import OctonionRank.LowerBound.RegularTenFlatCuspLabel

/-! The scalar computation at one label in the terminal argument, which extracts a
polynomial from the mixed blocks.  The pairings
of the two plus factors with the frame covectors produce the local hypothesis of
`six_label_polynomial_contradiction`. -/

namespace OctonionRank

variable {F : Type*} [Field F]

/-- The local computation at a label with `C(τ) ≠ 0`. -/
theorem cusp_local_nonzero [CharP F 2] (lam τ Cv Uv Lv hv Δv Fv D a0 a1 e0 e1 χe χf0 χf1 : F)
    (X0 X1 X2 Z K T0 T1 Y0 Y1 Y2 Z' K' : F) (hlam : lam ≠ 0) (hC : Cv ≠ 0)
    (g00 : X0 * Y0 = lam ^ 2 * (Cv * Cv)) (g10 : X1 * Y0 = lam ^ 2 * (τ ^ 2 * Cv * Cv))
    (g20 : X2 * Y0 = lam ^ 2 * (Uv * Cv)) (g01 : X0 * Y1 = lam ^ 2 * (Cv * (τ ^ 2 * Cv)))
    (g02 : X0 * Y2 = lam ^ 2 * (Cv * Uv))
    (p0 : X0 * K' + K * Y0 = lam ^ 2 * (τ ^ 2 * hv) ^ 2)
    (p2 : X2 * K' + K * Y2 = lam ^ 2 * Lv ^ 2)
    (hK : K = Z + X2 * χe + X0 * χf0 + X1 * χf1)
    (hK' : K' = Z' + Y2 * χe + Y0 * χf0 + Y1 * χf1)
    (hT0 : T0 = Z * a0 + X2 * e0) (hT1 : T1 = Z * a1 + X2 * e1)
    (hZ : Z * Z' = lam ^ 2 * Δv ^ 2)
    (hF : lam ^ 2 * Fv ^ 2 = D * (T0 + τ ^ 2 * T1) * Y0) :
    ∃ s s' : F, s * s' = Δv ^ 2 ∧ (s + s') * Cv = τ ^ 4 * hv ^ 2 ∧
      Fv ^ 2 = Cv * (D * (e0 + τ ^ 2 * e1) * Uv + D * (a0 + τ ^ 2 * a1) * s) ∧
      Cv * Lv ^ 2 + τ ^ 4 * hv ^ 2 * Uv = 0 := by
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have hX0 : X0 ≠ 0 := by
    intro h0; rw [h0, zero_mul] at g00
    exact (mul_ne_zero (pow_ne_zero 2 hlam) (mul_ne_zero hC hC)) g00.symm
  obtain ⟨σ, hσ0, eX0⟩ : ∃ σ : F, σ ≠ 0 ∧ X0 = σ * lam * Cv :=
    ⟨X0 / (lam * Cv), div_ne_zero hX0 (mul_ne_zero hlam hC), by field_simp⟩
  have eY0 : Y0 = lam * Cv / σ := by
    rw [eq_div_iff hσ0]; apply mul_left_cancel₀ (mul_ne_zero hlam hC)
    rw [eX0] at g00; linear_combination g00
  have hY0 : Y0 ≠ 0 := by rw [eY0]; exact div_ne_zero (mul_ne_zero hlam hC) hσ0
  have eX1 : X1 = σ * lam * (τ ^ 2 * Cv) := by
    apply mul_right_cancel₀ hY0
    rw [g10, eY0]; field_simp
  have eX2 : X2 = σ * lam * Uv := by
    apply mul_right_cancel₀ hY0
    rw [g20, eY0]; field_simp
  have eY1 : Y1 = lam * (τ ^ 2 * Cv) / σ := by
    apply mul_left_cancel₀ hX0
    rw [g01, eX0]; field_simp
  have eY2 : Y2 = lam * Uv / σ := by
    apply mul_left_cancel₀ hX0
    rw [g02, eX0]; field_simp
  refine ⟨Z / (σ * lam), σ * Z' / lam, ?_, ?_, ?_, ?_⟩
  · field_simp; linear_combination hZ
  · rw [hK', hK, eX0, eX1, eX2, eY0, eY1, eY2] at p0
    field_simp at p0
    field_simp
    linear_combination p0 + (-(σ * lam * Cv * (Uv * χe + Cv * χf0 + τ ^ 2 * Cv * χf1))) * h2
  · rw [hT0, hT1, eX2, eY0] at hF
    field_simp at hF
    apply mul_left_cancel₀ (pow_ne_zero 2 hlam)
    field_simp
    linear_combination hF
  · have hs : (Z / (σ * lam) + σ * Z' / lam) * Cv = τ ^ 4 * hv ^ 2 := by
      rw [hK', hK, eX0, eX1, eX2, eY0, eY1, eY2] at p0
      field_simp at p0
      field_simp
      linear_combination p0 + (-(σ * lam * Cv * (Uv * χe + Cv * χf0 + τ ^ 2 * Cv * χf1))) * h2
    rw [hK', hK, eX0, eX1, eX2, eY0, eY1, eY2] at p2
    field_simp at p2
    have hL : Lv ^ 2 = Uv * (Z / (σ * lam) + σ * Z' / lam) := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hlam)
      field_simp
      linear_combination -p2 + (σ * lam * Uv * (Uv * χe + Cv * χf0 + τ ^ 2 * Cv * χf1)) * h2
    rw [hL, ← hs]
    linear_combination (Uv * (Z / (σ * lam) + σ * Z' / lam) * Cv) * h2

/-- The local computation at a label with `C(τ) = 0`. -/
theorem cusp_local_zero [CharP F 2] (lam τ hv Fv D a0 a1 e0 e1 χe χf0 χf1 : F)
    (X0 X1 X2 Z K T0 T1 Y0 : F) (hlam : lam ≠ 0)
    (g00 : X0 * Y0 = 0) (g10 : X1 * Y0 = 0) (g20 : X2 * Y0 = 0)
    (p0 : X0 * K' + K * Y0 = lam ^ 2 * (τ ^ 2 * hv) ^ 2)
    (hK : K = Z + X2 * χe + X0 * χf0 + X1 * χf1)
    (hT0 : T0 = Z * a0 + X2 * e0) (hT1 : T1 = Z * a1 + X2 * e1)
    (hF : lam ^ 2 * Fv ^ 2 = D * (T0 + τ ^ 2 * T1) * Y0) (Av : F)
    (hA : Av ^ 2 = D * (a0 + τ ^ 2 * a1)) :
    Fv = 0 ∨ Fv = τ ^ 2 * hv * Av := by
  by_cases hY : Y0 = 0
  · left
    rw [hY, mul_zero] at hF
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
      ((mul_eq_zero.mp hF).resolve_left (pow_ne_zero 2 hlam))
  · right
    have hX0 : X0 = 0 := (mul_eq_zero.mp g00).resolve_right hY
    have hX1 : X1 = 0 := (mul_eq_zero.mp g10).resolve_right hY
    have hX2 : X2 = 0 := (mul_eq_zero.mp g20).resolve_right hY
    rw [hX0, hX1, hX2] at hK
    rw [hX0, hK] at p0
    rw [hT0, hT1, hX2] at hF
    apply eq_of_sq_eq_sq_char_two
    apply mul_left_cancel₀ (pow_ne_zero 2 hlam)
    rw [hF, mul_pow, mul_pow, hA]
    linear_combination (D * (a0 + τ ^ 2 * a1)) * p0

end OctonionRank
