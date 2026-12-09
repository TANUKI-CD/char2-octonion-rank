import OctonionRank.LowerBound.PairedQuadricSmoothCoreBasic

/-! The semisimple twist `H = diag(t, t')` with multiplier `σ² = t t' ≠ 1`: the identity `Θ = 0`
forces the two mixed rows of `D` to vanish on the pure coordinates. -/

namespace OctonionRank

open Module Matrix

variable {F : Type*} [Field F]

namespace SmoothPairCore

variable (K : SmoothPairCore F)

/-- Mixed rows of `D` vanish on pure columns (semisimple twist, nonunit multiplier). -/
theorem ss_mixed_rows [CharP F 2] [IsAlgClosed F] (hG : K.G = 1) (t t' σ : F)
    (hH : K.H = !![t, 0; 0, t']) (hσ : σ ^ 2 = t * t') (hσ0 : σ ≠ 0) (hσ1 : σ ≠ 1) (ht : t ≠ 0) :
    K.D (e2 0 0) 0 1 = 0 ∧ K.D (e2 0 0) 1 0 = 0 ∧ K.D (e2 1 1) 0 1 = 0 ∧
      K.D (e2 1 1) 1 0 = 0 := by
  let ν : Matrix (Fin 2) (Fin 2) F →ₗ[F] F := t • entry2 0 1 + σ • entry2 1 0
  let l : Matrix (Fin 2) (Fin 2) F →ₗ[F] F := entry2 1 0
  have hWe : ∀ u : Matrix (Fin 2) (Fin 2) F, (uᵀ * K.H + σ • u) 0 1 = t' * u 1 0 + σ * u 0 1 ∧
      (uᵀ * K.H + σ • u) 1 0 = t * u 0 1 + σ * u 1 0 := by
    intro u; rw [hH]; simp [Matrix.mul_apply, Fin.sum_univ_two]; constructor <;> ring
  have hν : ∀ u, ν (uᵀ * K.H + σ • u) = 0 := by
    intro u
    simp only [ν, LinearMap.add_apply, LinearMap.smul_apply, entry2_apply, smul_eq_mul,
      (hWe u).1, (hWe u).2]
    linear_combination (norm := char2_ring) u 1 0 * hσ
  have hl : ∀ u, l (uᵀ * K.H + σ • u) = ν u := by
    intro u
    simp only [l, ν, LinearMap.add_apply, LinearMap.smul_apply, entry2_apply, smul_eq_mul,
      (hWe u).2]
  have hdetH : σ ^ 2 = K.H.det := by rw [hH, Matrix.det_fin_two_of, hσ]; ring
  have th := K.theta hG σ hdetH ν l hν hl
  have dz : ∀ (a b c d : Fin 2), (e2 a b + e2 c d : Matrix (Fin 2) (Fin 2) F).det = 0 ∨ True :=
    fun _ _ _ _ => Or.inr trivial
  have T1 := th (e2 0 0) (by simp [e2, Matrix.det_fin_two])
  have T2 := th (e2 0 0 + e2 0 1) (by simp [e2, Matrix.det_fin_two])
  have T3 := th (e2 0 1) (by simp [e2, Matrix.det_fin_two])
  have T4 := th (e2 1 1) (by simp [e2, Matrix.det_fin_two])
  have T5 := th (e2 1 0 + e2 1 1) (by simp [e2, Matrix.det_fin_two])
  have T6 := th (e2 1 0) (by simp [e2, Matrix.det_fin_two])
  simp only [map_add, ν, l, LinearMap.add_apply, LinearMap.smul_apply, entry2_apply, smul_eq_mul,
    Matrix.add_apply, e2_apply] at T1 T2 T3 T4 T5 T6
  simp at T1 T2 T3 T4 T5 T6
  have hq : σ ^ 2 + σ ≠ 0 := by
    intro h0
    have : σ * (σ + 1) = 0 := by linear_combination h0
    rcases mul_eq_zero.mp this with h | h
    · exact hσ0 h
    · exact hσ1 (by linear_combination (norm := char2_ring) h)
  have h1 : t * K.D (e2 0 0) 0 1 + σ * K.D (e2 0 0) 1 0 = 0 := T1
  have h4 : t * K.D (e2 1 1) 0 1 + σ * K.D (e2 1 1) 1 0 = 0 := T4
  have a10 : K.D (e2 0 0) 1 0 = 0 := by
    have : ((σ ^ 2 + σ) * t) * K.D (e2 0 0) 1 0 = 0 := by
      linear_combination (norm := char2_ring) T2 - T3 + (K.D (e2 0 0) 0 1 * t + K.D (e2 0 0) 1 0 * σ +
        2 * (t * K.D (e2 0 1) 0 1 + σ * K.D (e2 0 1) 1 0) + t) * h1
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero hq ht)
  have a01 : K.D (e2 0 0) 0 1 = 0 := by
    rw [a10, mul_zero, add_zero] at h1; exact (mul_eq_zero.mp h1).resolve_left ht
  have b10 : K.D (e2 1 1) 1 0 = 0 := by
    have : ((σ ^ 2 + σ) * σ) * K.D (e2 1 1) 1 0 = 0 := by
      linear_combination (norm := char2_ring) T5 - T6 + (K.D (e2 1 1) 0 1 * t + K.D (e2 1 1) 1 0 * σ +
        2 * (t * K.D (e2 1 0) 0 1 + σ * K.D (e2 1 0) 1 0) + σ + (σ ^ 2 + σ)) * h4
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero hq hσ0)
  have b01 : K.D (e2 1 1) 0 1 = 0 := by
    rw [b10, mul_zero, add_zero] at h4; exact (mul_eq_zero.mp h4).resolve_left ht
  exact ⟨a01, a10, b01, b10⟩

end SmoothPairCore

end OctonionRank
