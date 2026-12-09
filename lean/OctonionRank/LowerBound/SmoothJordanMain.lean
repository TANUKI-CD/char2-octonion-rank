import OctonionRank.LowerBound.SmoothJordanZE

/-! Exclusion of the Jordan twist `H = σ [[1,1],[0,1]]` (with `G = 1`) for a smooth pair core
(`smooth_polar_pair_exclusion`, the unipotent case for both the unit and the nonunit
multiplier). The identity `Θ = 0` forces `(D e₀₁)₀₀, (D e₁₀)₀₀ ∈ {0, σ + 1}` and
`(D e₁₁)₀₀ = 0`; each of the four combinations is excluded separately. -/

namespace OctonionRank

open Module Matrix

variable {F : Type*} [Field F]

/-- A smooth pair core with `G = 1` and a Jordan twist `H = σ [[1,1],[0,1]]` does not exist. -/
theorem SmoothPairCore.false_of_jordan [CharP F 2] [IsAlgClosed F] (K : SmoothPairCore F)
    (hG : K.G = 1) (σ : F) (hσ : σ ≠ 0) (hH : K.H = !![σ, σ; 0, σ]) : False := by
  obtain ⟨-, c2, c3, h11, -, -, -⟩ := K.jordan_coeffs hG σ hσ hH
  dsimp only at c2 c3 h11
  have hd01 : K.D (e2 0 1) 0 0 = 0 ∨ K.D (e2 0 1) 0 0 = σ + 1 := by
    have : K.D (e2 0 1) 0 0 * (K.D (e2 0 1) 0 0 + (σ + 1)) = 0 := by linear_combination c2
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl h
    · exact Or.inr (by linear_combination (norm := char2_ring) h)
  have hd10 : K.D (e2 1 0) 0 0 = 0 ∨ K.D (e2 1 0) 0 0 = σ + 1 := by
    have : K.D (e2 1 0) 0 0 * (K.D (e2 1 0) 0 0 + (σ + 1)) = 0 := by linear_combination c3
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl h
    · exact Or.inr (by linear_combination (norm := char2_ring) h)
  by_cases he : σ + 1 = 0
  · rw [he] at hd01 hd10
    exact K.jordan_false_00 hG σ hσ hH (hd01.elim id id) (hd10.elim id id) h11
  rcases hd01 with h1 | h1 <;> rcases hd10 with h2 | h2
  · exact K.jordan_false_00 hG σ hσ hH h1 h2 h11
  · exact K.jordan_false_0e hG σ hσ hH he h1 h2
  · exact K.jordan_false_e0 hG σ hσ hH he h1 h2
  · exact K.jordan_false_ee hG σ hσ hH he h1 h2

end OctonionRank
