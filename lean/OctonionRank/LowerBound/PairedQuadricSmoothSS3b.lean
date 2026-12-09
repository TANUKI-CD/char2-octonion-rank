import OctonionRank.LowerBound.PairedQuadricSmoothSS3

/-! The semisimple nonunit case: the quartic `Π` in the parameter `z = r' + σ r` vanishing at
all nodes of both charts, and its nonvanishing. -/

namespace OctonionRank

open Module Matrix Polynomial

variable {F : Type*} [Field F]

/-- The chart quartic (scaled by `(σ² + σ)²`). -/
noncomputable def chartQuartic (t t' σ ab c1 c2 : F) : F[X] :=
  (C t' * (C (σ ^ 2 + σ) * X + C (t + σ) * (X ^ 2 + X)) + C (c1 * (σ ^ 2 + σ))) *
      (C (σ ^ 2 + σ) * X + C (t + σ) * (X ^ 2 + X) + C (c2 * (σ ^ 2 + σ))) +
    C ab * ((X ^ 2 + X) ^ 2 + C (σ ^ 2 + σ) * (X ^ 2 + X))

theorem chartQuartic_eval (t t' σ ab c1 c2 z : F) :
    (chartQuartic t t' σ ab c1 c2).eval z =
      (t' * ((σ ^ 2 + σ) * z + (t + σ) * (z ^ 2 + z)) + c1 * (σ ^ 2 + σ)) *
        ((σ ^ 2 + σ) * z + (t + σ) * (z ^ 2 + z) + c2 * (σ ^ 2 + σ)) +
      ab * ((z ^ 2 + z) ^ 2 + (σ ^ 2 + σ) * (z ^ 2 + z)) := by
  simp [chartQuartic]

/-- A node relation gives a root of the chart quartic. -/
theorem chartQuartic_root [CharP F 2] (t t' σ ab c1 c2 r r' : F)
    (hz : (r' + σ * r) ^ 2 + (r' + σ * r) = (σ ^ 2 + σ) * r)
    (h : (t' * (r' + r * t) + c1) * (r' + r * t + c2) = ab * (r ^ 2 + r)) :
    (chartQuartic t t' σ ab c1 c2).eval (r' + σ * r) = 0 := by
  rw [chartQuartic_eval]
  set z := r' + σ * r with hzdef
  set q := σ ^ 2 + σ with hq
  have e : r' + r * t = z + (t + σ) * r := by rw [hzdef]; ring_nf; char2_ring
  rw [e] at h
  linear_combination (norm := char2_ring) q ^ 2 * h +
    (t' * (t + σ) * (q * z + c2 * q) + (t + σ) * (t' * q * z + c1 * q) +
      t' * (t + σ) ^ 2 * (z ^ 2 + z + q * r) + ab * (z ^ 2 + z + q * r + q)) * hz

theorem chartQuartic_ne_zero [CharP F 2] (t t' σ ab c1 c2 : F) (hσ : σ ^ 2 = t * t')
    (hσ0 : σ ≠ 0) (hσ1 : σ ≠ 1) (hc : t' * c2 + c1 = t' + σ ^ 2) :
    chartQuartic t t' σ ab c1 c2 ≠ 0 := by
  intro h0
  have e4 := congrArg (fun p => coeff p 4) h0
  have e1 := congrArg (fun p => coeff p 1) h0
  have hexp : chartQuartic t t' σ ab c1 c2 =
      C (t ^ 2 * t' + t' * σ ^ 2 + ab) * X ^ 4 +
      C (t' * σ ^ 4 + t * t' * σ ^ 2 * c2 + t' * σ ^ 3 * c2 + t * σ ^ 2 * c1 + σ ^ 3 * c1 +
        t * t' * σ * c2 + t' * σ ^ 2 * c2 + t ^ 2 * t' + σ ^ 2 * ab + t * σ * c1 + σ ^ 2 * c1 +
        σ * ab + ab) * X ^ 2 +
      C (t' * σ ^ 4 * c2 + σ ^ 4 * c1 + t * t' * σ ^ 2 * c2 + t' * σ ^ 3 * c2 + t * σ ^ 2 * c1 +
        σ ^ 3 * c1 + t * t' * σ * c2 + σ ^ 2 * ab + t * σ * c1 + σ * ab) * X +
      C (σ ^ 4 * c1 * c2 + σ ^ 2 * c1 * c2) := by
    simp only [chartQuartic, C_add, C_mul, C_pow]
    char2_ring
  rw [hexp] at e4 e1
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at e4 e1
  norm_num at e4 e1
  have : (σ ^ 2 + σ) * σ ^ 2 * (σ + 1) ^ 2 = 0 := by
    linear_combination (norm := char2_ring) e1 + (σ ^ 2 + σ) * e4 +
      (σ ^ 2 + σ) * (σ ^ 2 + t) * hc + (σ ^ 2 + σ) * (1 + t) * hσ
  have hs1 : σ + 1 ≠ 0 := fun h => hσ1 (by linear_combination (norm := char2_ring) h)
  have hq : σ ^ 2 + σ ≠ 0 := by
    have : σ ^ 2 + σ = σ * (σ + 1) := by ring
    rw [this]; exact mul_ne_zero hσ0 hs1
  exact mul_ne_zero (mul_ne_zero hq (pow_ne_zero 2 hσ0)) (pow_ne_zero 2 hs1) this

/-- The two chart quartics agree under the determinant relations of the mixed block. -/
theorem chartQuartic_charts [CharP F 2] (t t' σ ab d11 d12 d21 d22 z : F) (hσ : σ ^ 2 = t * t')
    (R1 : d11 + d22 = 1) (R2 : t * d12 + t' * d21 = σ ^ 2) (R3 : d11 * d22 = d12 * d21) :
    (chartQuartic t t' σ ab (t * d12 + t' * d22) (d11 + d21)).eval z =
      (chartQuartic t' t σ ab (t * d11 + t' * d21) (d12 + d22)).eval z := by
  rw [chartQuartic_eval, chartQuartic_eval]
  linear_combination (norm := char2_ring) (z ^ 2 * t ^ 2 * σ * d12 + z ^ 2 * t * t' * σ * d12 + z * t ^ 2 * σ ^ 2 * d12 + z * t * t' * σ ^ 2 * d12 + z ^ 2 * t * t' * σ * d21 + z ^ 2 * t' ^ 2 * σ * d21 + z * t * t' * σ ^ 2 * d21 + z * t' ^ 2 * σ ^ 2 * d21 + t ^ 3 * d12 ^ 2 * d22 + t ^ 2 * t' * d12 ^ 2 * d22 + t * t' * σ ^ 2 * d21 * d22 + t' ^ 2 * σ ^ 2 * d21 * d22 + t ^ 2 * t' * d12 * d21 * d22 + t * t' ^ 2 * d12 * d21 * d22 + z ^ 2 * t ^ 2 * d12 + z ^ 2 * t * t' * d12 + z * t ^ 2 * σ * d12 + z * t * t' * σ * d12 + z ^ 2 * t * t' * d21 + z ^ 2 * t' ^ 2 * d21 + z * t * t' * σ * d21 + z * t' ^ 2 * σ * d21 + t * σ ^ 2 * d22 + t' * σ ^ 2 * d22) * R1 + (z ^ 2 * t * σ ^ 2 + z ^ 2 * t' * σ ^ 2 + z ^ 2 * t * σ * d11 + z ^ 2 * t' * σ * d11 + z * t * σ ^ 2 * d11 + z * t' * σ ^ 2 * d11 + z ^ 2 * t * σ * d22 + z ^ 2 * t' * σ * d22 + z * t * σ ^ 2 * d22 + z * t' * σ ^ 2 * d22 + t * σ ^ 2 * d11 * d22 + t' * σ ^ 2 * d11 * d22 + t ^ 2 * d11 * d12 * d22 + t * t' * d11 * d12 * d22 + t * σ ^ 2 * d22 ^ 2 + t' * σ ^ 2 * d22 ^ 2 + t ^ 2 * d12 * d22 ^ 2 + t * t' * d12 * d22 ^ 2 + z ^ 2 * t * d11 + z ^ 2 * t' * d11 + z * t * σ * d11 + z * t' * σ * d11 + z ^ 2 * t * d22 + z ^ 2 * t' * d22 + z * t * σ * d22 + z * t' * σ * d22 + t * σ ^ 2 * d22 + t' * σ ^ 2 * d22 + t ^ 2 * d12 * d22 + t * t' * d12 * d22 + z ^ 2 * t + z ^ 2 * t') * R2 +
    (t * σ ^ 4 + t' * σ ^ 4 + t * σ ^ 2 + t' * σ ^ 2) * (R3 + d22 * R1) + (z ^ 4 * t + z ^ 4 * t' + z ^ 2 * t + z ^ 2 * t') * hσ

namespace SmoothPairCore

variable (K : SmoothPairCore F)

/-- A nonzero quartic in `z = r' + σ r` vanishes at all nodes with `u₀₀ ≠ 0` or `u₁₁ ≠ 0`. -/
theorem ss_quartic [CharP F 2] [IsAlgClosed F] (hG : K.G = 1) (t t' σ : F)
    (hH : K.H = !![t, 0; 0, t']) (hσ : σ ^ 2 = t * t') (hσ0 : σ ≠ 0) (hσ1 : σ ≠ 1)
    (ht : t ≠ 0) (htt : t ≠ t') :
    ∃ P : F[X], P ≠ 0 ∧ P.natDegree ≤ 4 ∧
      ∀ s, (K.N.u s 0 0 ≠ 0 ∨ K.N.u s 1 1 ≠ 0) → P.eval (K.r' s + σ * K.r s) = 0 := by
  obtain ⟨R1, R2, R3⟩ := K.ss_det_relations hG t t' σ hH hσ hσ0 hσ1 ht htt
  obtain ⟨ab, hab⟩ := K.ss_node_relations hG t t' σ hH hσ hσ0 hσ1 ht
  have hdetH : K.H.det = σ ^ 2 := by rw [hH, Matrix.det_fin_two_of, hσ]; ring
  refine ⟨chartQuartic t t' σ ab (t * K.D (e2 1 0) 0 1 + t' * K.D (e2 1 0) 1 0)
    (K.D (e2 0 1) 0 1 + K.D (e2 0 1) 1 0), ?_, ?_, fun s hs => ?_⟩
  · apply chartQuartic_ne_zero t t' σ ab _ _ hσ hσ0 hσ1
    linear_combination t' * R1 + R2
  · unfold chartQuartic; compute_degree
  · have hz := K.z_sq hG σ hdetH s
    obtain ⟨h1, h2⟩ := hab s
    rcases hs with hs | hs
    · apply chartQuartic_root _ _ _ _ _ _ _ _ hz
      exact mul_right_cancel₀ (pow_ne_zero 2 hs) (by linear_combination h1)
    · rw [chartQuartic_charts t t' σ ab _ _ _ _ _ hσ R1 R2 R3]
      apply chartQuartic_root _ _ _ _ _ _ _ _ hz
      exact mul_right_cancel₀ (pow_ne_zero 2 hs) (by linear_combination h2)

end SmoothPairCore

end OctonionRank
