import OctonionRank.LowerBound.PairedQuadricSmoothSS4a

/-! The node equations of the semisimple pencil, block by block. -/

namespace OctonionRank

open Module Matrix Polynomial Finset

variable {F : Type*} [Field F]

/-- Two vectors in the kernel of a nonzero `2 × 2` matrix are proportional. -/
theorem wedge_of_ker (a b c d x0 x1 y0 y1 : F) (h : (a ≠ 0 ∨ b ≠ 0) ∨ (c ≠ 0 ∨ d ≠ 0))
    (hx0 : a * x0 + b * x1 = 0) (hx1 : c * x0 + d * x1 = 0) (hy0 : a * y0 + b * y1 = 0)
    (hy1 : c * y0 + d * y1 = 0) : x0 * y1 = x1 * y0 := by
  have e1 : a * (x0 * y1 - x1 * y0) = 0 := by linear_combination y1 * hx0 - x1 * hy0
  have e2 : b * (x0 * y1 - x1 * y0) = 0 := by linear_combination x0 * hy0 - y0 * hx0
  have e3 : c * (x0 * y1 - x1 * y0) = 0 := by linear_combination y1 * hx1 - x1 * hy1
  have e4 : d * (x0 * y1 - x1 * y0) = 0 := by linear_combination x0 * hy1 - y0 * hx1
  rcases h with (h | h) | (h | h)
  · exact sub_eq_zero.mp ((mul_eq_zero.mp e1).resolve_left h)
  · exact sub_eq_zero.mp ((mul_eq_zero.mp e2).resolve_left h)
  · exact sub_eq_zero.mp ((mul_eq_zero.mp e3).resolve_left h)
  · exact sub_eq_zero.mp ((mul_eq_zero.mp e4).resolve_left h)

namespace SmoothPairCore

variable (K : SmoothPairCore F)

/-- The four block equations of the scaled pencil at a node. -/
theorem ss_node_eqs [CharP F 2] [IsAlgClosed F] (hG : K.G = 1) (t t' σ : F)
    (hH : K.H = !![t, 0; 0, t']) (hσ : σ ^ 2 = t * t') (hσ0 : σ ≠ 0) (hσ1 : σ ≠ 1)
    (ht : t ≠ 0) (s : Fin 10) :
    let w := K.r' s + σ * K.r s
    let q := σ ^ 2 + σ
    let u := K.N.u s
    (q * (K.D (e2 0 0) 0 0 + w) + (w ^ 2 + w) * (t + σ)) * u 0 0 +
        q * K.D (e2 1 1) 0 0 * u 1 1 + q * K.D (e2 0 1) 0 0 * u 0 1 +
        q * K.D (e2 1 0) 0 0 * u 1 0 = 0 ∧
      q * K.D (e2 0 0) 1 1 * u 0 0 +
        (q * (K.D (e2 1 1) 1 1 + w) + (w ^ 2 + w) * (t' + σ)) * u 1 1 +
        q * K.D (e2 0 1) 1 1 * u 0 1 + q * K.D (e2 1 0) 1 1 * u 1 0 = 0 ∧
      (q * (K.D (e2 0 1) 0 1 + w) + (w ^ 2 + w) * σ) * u 0 1 +
        (q * K.D (e2 1 0) 0 1 + (w ^ 2 + w) * t') * u 1 0 = 0 ∧
      (q * K.D (e2 0 1) 1 0 + (w ^ 2 + w) * t) * u 0 1 +
        (q * (K.D (e2 1 0) 1 0 + w) + (w ^ 2 + w) * σ) * u 1 0 = 0 := by
  intro w q u
  simp only [w, q, u]
  obtain ⟨a01, a10, b01, b10⟩ := K.ss_mixed_rows hG t t' σ hH hσ hσ0 hσ1 ht
  have hdetH : K.H.det = σ ^ 2 := by rw [hH, Matrix.det_fin_two_of, hσ]; ring
  have e := K.eigen_W hG σ s
  have hz := K.z_sq hG σ hdetH s
  have g00 := congrFun (congrFun e 0) 0
  have g11 := congrFun (congrFun e 1) 1
  have g01 := congrFun (congrFun e 0) 1
  have g10 := congrFun (congrFun e 1) 0
  rw [K.D_apply_entries] at g00 g11 g01 g10
  rw [hH] at g00 g11 g01 g10
  simp [Matrix.mul_apply, Fin.sum_univ_two, a01, a10, b01, b10] at g00 g11 g01 g10
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (norm := char2_ring) (σ ^ 2 + σ) * g00 + (t + σ) * K.N.u s 0 0 * hz
  · linear_combination (norm := char2_ring) (σ ^ 2 + σ) * g11 + (t' + σ) * K.N.u s 1 1 * hz
  · linear_combination (norm := char2_ring) (σ ^ 2 + σ) * g01 +
      (t' * K.N.u s 1 0 + σ * K.N.u s 0 1) * hz
  · linear_combination (norm := char2_ring) (σ ^ 2 + σ) * g10 +
      (t * K.N.u s 0 1 + σ * K.N.u s 1 0) * hz

end SmoothPairCore

end OctonionRank
