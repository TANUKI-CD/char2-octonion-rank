import OctonionRank.LowerBound.CuspQuarticBridgeIndep

/-! Scalar lemmas for the bridge: the homogeneous parameter of a label from the split minors,
and the triviality of the common kernel of four independent covectors. -/

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

theorem sq_eq_zero_char_two [CharP F 2] {x : F} (h : x ^ 2 = 0) : x = 0 :=
  pow_eq_zero_iff (by norm_num) |>.mp h

/-- The homogeneous parameter of a label. -/
theorem param_exists [CharP F 2] [IsAlgClosed F] (X₁ X₂ X₃ Y₃ L₁ L₂ L₃ M₁ M₂ M₃ : F)
    (h12 : X₁ * L₂ ^ 2 = X₂ * L₁ ^ 2) (h13 : X₁ * L₃ ^ 2 = X₃ * L₁ ^ 2)
    (h23 : X₂ * L₃ ^ 2 = X₃ * L₂ ^ 2) (m12 : X₁ * M₂ ^ 2 = X₂ * M₁ ^ 2)
    (m13 : X₁ * M₃ ^ 2 = Y₃ * M₁ ^ 2) (m23 : X₂ * M₃ ^ 2 = Y₃ * M₂ ^ 2)
    (hne : X₁ ≠ 0 ∨ X₂ ≠ 0 ∨ X₃ ≠ 0 ∨ Y₃ ≠ 0) :
    ∃ s₀ s₁ : F, (s₀ ≠ 0 ∨ s₁ ≠ 0) ∧ s₀ ^ 2 * X₂ + s₁ ^ 2 * X₁ = 0 ∧
      s₀ * L₂ + s₁ * L₁ = 0 ∧ s₀ * M₂ + s₁ * M₁ = 0 := by
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  by_cases hX : X₁ ≠ 0 ∨ X₂ ≠ 0
  · obtain ⟨s₀, hs₀⟩ := IsAlgClosed.exists_pow_nat_eq X₁ (by norm_num : 0 < 2)
    obtain ⟨s₁, hs₁⟩ := IsAlgClosed.exists_pow_nat_eq X₂ (by norm_num : 0 < 2)
    refine ⟨s₀, s₁, ?_, ?_, ?_, ?_⟩
    · rcases hX with h | h
      · left; rintro rfl; apply h; rw [← hs₀]; ring
      · right; rintro rfl; apply h; rw [← hs₁]; ring
    · rw [hs₀, hs₁]; linear_combination X₁ * X₂ * h2
    · apply sq_eq_zero_char_two
      linear_combination L₂ ^ 2 * hs₀ + L₁ ^ 2 * hs₁ + h12 +
        (s₀ * L₂ * s₁ * L₁ + X₂ * L₁ ^ 2) * h2
    · apply sq_eq_zero_char_two
      linear_combination M₂ ^ 2 * hs₀ + M₁ ^ 2 * hs₁ + m12 +
        (s₀ * M₂ * s₁ * M₁ + X₂ * M₁ ^ 2) * h2
  · push Not at hX
    obtain ⟨hX₁, hX₂⟩ := hX
    subst hX₁; subst hX₂
    have hL : X₃ ≠ 0 → L₁ = 0 ∧ L₂ = 0 := fun h => ⟨sq_eq_zero_char_two
      ((mul_eq_zero.mp (by linear_combination -h13 : X₃ * L₁ ^ 2 = 0)).resolve_left h),
      sq_eq_zero_char_two ((mul_eq_zero.mp (by linear_combination -h23 : X₃ * L₂ ^ 2 = 0)).resolve_left h)⟩
    have hM : Y₃ ≠ 0 → M₁ = 0 ∧ M₂ = 0 := fun h => ⟨sq_eq_zero_char_two
      ((mul_eq_zero.mp (by linear_combination -m13 : Y₃ * M₁ ^ 2 = 0)).resolve_left h),
      sq_eq_zero_char_two ((mul_eq_zero.mp (by linear_combination -m23 : Y₃ * M₂ ^ 2 = 0)).resolve_left h)⟩
    by_cases h3 : X₃ ≠ 0
    · obtain ⟨hL1, hL2⟩ := hL h3
      by_cases hMz : M₁ = 0 ∧ M₂ = 0
      · exact ⟨1, 0, Or.inl one_ne_zero, by ring, by rw [hL2]; ring, by rw [hMz.2]; ring⟩
      · refine ⟨M₁, M₂, ?_, by ring, by rw [hL1, hL2]; ring, by linear_combination M₁ * M₂ * h2⟩
        by_contra h; push Not at h; exact hMz h
    · push Not at h3
      have hY : Y₃ ≠ 0 := by
        rcases hne with h | h | h | h
        · exact absurd rfl h
        · exact absurd rfl h
        · exact absurd h3 h
        · exact h
      obtain ⟨hM1, hM2⟩ := hM hY
      by_cases hLz : L₁ = 0 ∧ L₂ = 0
      · exact ⟨1, 0, Or.inl one_ne_zero, by ring, by rw [hLz.2]; ring, by rw [hM2]; ring⟩
      · refine ⟨L₁, L₂, ?_, by ring, by linear_combination L₁ * L₂ * h2, by rw [hM1, hM2]; ring⟩
        by_contra h; push Not at h; exact hLz h

/-- Four independent covectors have no common nonzero kernel vector. -/
theorem kill_basis4 {v : Fin 4 → Vec 4 F} (hv : LinearIndependent F v) {z : Vec 4 F}
    (hz : ∀ i, dot (v i) z = 0) : z = 0 := by
  have hspan : Submodule.span F (Set.range v) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hv, Fintype.card_fin, Module.finrank_fin_fun]
  have hall : ∀ y ∈ Submodule.span F (Set.range v), dot y z = 0 := by
    intro y hy
    refine Submodule.span_induction (p := fun y _ => dot y z = 0) ?_ (by simp [dot]) ?_ ?_ hy
    · rintro _ ⟨i, rfl⟩; exact hz i
    · intro x y _ _ hx hy; simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib] at *
      rw [hx, hy, add_zero]
    · intro c x _ hx; simp only [dot, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum] at *
      rw [hx, mul_zero]
  funext i
  have := hall (Pi.single i 1) (by rw [hspan]; trivial)
  rw [dot_single_left'] at this
  exact this

end OctonionRank
