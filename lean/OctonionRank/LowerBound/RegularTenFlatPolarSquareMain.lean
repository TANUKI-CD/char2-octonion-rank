import OctonionRank.LowerBound.RegularTenFlatPolarSquareAlg

/-! Chart lemmas for the complementary case with three-dimensional polar span and independent
dyads. The final contradiction is proved in `RegularTenFlatPolarSquareFinal`. -/

namespace OctonionRank

open Module Polynomial

variable {F : Type*} [Field F]

/-- The two spanning vectors of the plane with parameter `μ` in the affine chart. -/
def chartP₁ (r12 r13 μ : F) : Vec 4 F := ![1, 0, μ * r12, μ * r13]

def chartP₂ (r02 r03 μ : F) : Vec 4 F := ![0, 1, μ * r02, μ * r03]

/-- A vector whose square satisfies the two chart equations lies in the chart plane. -/
theorem mem_chart_of_sq [CharP F 2] (r02 r03 r12 r13 μ : F) (ρ : Vec 4 F)
    (h1 : ρ 2 ^ 2 = μ ^ 2 * (r12 ^ 2 * ρ 0 ^ 2 + r02 ^ 2 * ρ 1 ^ 2))
    (h2 : ρ 3 ^ 2 = μ ^ 2 * (r13 ^ 2 * ρ 0 ^ 2 + r03 ^ 2 * ρ 1 ^ 2)) :
    ρ ∈ Submodule.span F {chartP₁ r12 r13 μ, chartP₂ r02 r03 μ} := by
  have hc2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have e2 : ρ 2 = μ * (r12 * ρ 0 + r02 * ρ 1) := by
    have : (ρ 2 - μ * (r12 * ρ 0 + r02 * ρ 1)) ^ 2 = 0 := by
      linear_combination h1 + (-(ρ 2 * μ * (r12 * ρ 0 + r02 * ρ 1)) +
        μ ^ 2 * (r12 ^ 2 * ρ 0 ^ 2 + r02 ^ 2 * ρ 1 ^ 2) + μ ^ 2 * r12 * ρ 0 * r02 * ρ 1) * hc2
    exact sub_eq_zero.mp (pow_eq_zero_iff (by norm_num) |>.mp this)
  have e3 : ρ 3 = μ * (r13 * ρ 0 + r03 * ρ 1) := by
    have : (ρ 3 - μ * (r13 * ρ 0 + r03 * ρ 1)) ^ 2 = 0 := by
      linear_combination h2 + (-(ρ 3 * μ * (r13 * ρ 0 + r03 * ρ 1)) +
        μ ^ 2 * (r13 ^ 2 * ρ 0 ^ 2 + r03 ^ 2 * ρ 1 ^ 2) + μ ^ 2 * r13 * ρ 0 * r03 * ρ 1) * hc2
    exact sub_eq_zero.mp (pow_eq_zero_iff (by norm_num) |>.mp this)
  refine Submodule.mem_span_pair.mpr ⟨ρ 0, ρ 1, ?_⟩
  funext i
  fin_cases i <;> simp [chartP₁, chartP₂, e2, e3] <;> ring

namespace RegularSide

variable (s : RegularSide F)

/-- Chart for the nonsquare labels other than `b`: their factors lie in a chart plane. -/
theorem complementary_chart [CharP F 2] (hind : LinearIndependent F s.dyad)
    (hx : ∀ t, s.x t ≠ 0) (hy : ∀ t, s.y t ≠ 0) (h3 : finrank F s.polarSpan = 3)
    {b t₀ : Fin 10} (hxb : s.x b = Pi.single 2 1) (hyb : s.y b = Pi.single 3 1)
    (hsq : polarPart (s.dyad t₀) = 0) {r02 r03 r12 r13 : F}
    (hfac : ∀ u, PairIndependent (s.x u) (s.y u) → ∃ l m : F, (l ≠ 0 ∨ m ≠ 0) ∧
        s.x u ∈ Submodule.span F {![l, 0, m * r12, m * r13], ![0, l, m * r02, m * r03]} ∧
        s.y u ∈ Submodule.span F {![l, 0, m * r12, m * r13], ![0, l, m * r02, m * r03]})
    {u : Fin 10} (hu : PairIndependent (s.x u) (s.y u)) (hub : u ≠ b) (hut : u ≠ t₀) :
    ∃ μ : F, s.x u ∈ Submodule.span F {chartP₁ r12 r13 μ, chartP₂ r02 r03 μ} ∧
      s.y u ∈ Submodule.span F {chartP₁ r12 r13 μ, chartP₂ r02 r03 μ} := by
  obtain ⟨l, m, hlm, hxu, hyu⟩ := hfac u hu
  by_cases hl : l = 0
  · exfalso
    subst hl
    obtain ⟨p1, p2, hp⟩ := Submodule.mem_span_pair.mp hxu
    obtain ⟨q1, q2, hq⟩ := Submodule.mem_span_pair.mp hyu
    have hbt : b ≠ t₀ := by
      rintro rfl
      have := congrFun (congrFun hsq 2) 3
      rw [polarPart_apply] at this
      simp [dyad, hxb, hyb] at this
    have hx0 : s.x u 0 = 0 := by rw [← hp]; simp
    have hx1 : s.x u 1 = 0 := by rw [← hp]; simp
    have hy0 : s.y u 0 = 0 := by rw [← hq]; simp
    have hy1 : s.y u 1 = 0 := by rw [← hq]; simp
    apply s.polar_proportional_false hind hx hy h3 hsq hut hbt hub
      (s.x u 2 * s.y u 3 + s.x u 3 * s.y u 2)
    apply alt_ext (polarPart_dyadMatrix_isAlt (s.x u) (s.y u))
      (isAlt_smul _ (polarPart_dyadMatrix_isAlt (s.x b) (s.y b))) <;>
      simp [polarPart_apply, dyad, dyadMatrix, hxb, hyb, hx0, hx1, hy0, hy1]
  · refine ⟨m / l, ?_, ?_⟩
    · have hsub : Submodule.span F {![l, 0, m * r12, m * r13], ![0, l, m * r02, m * r03]} ≤
          Submodule.span F {chartP₁ r12 r13 (m / l), chartP₂ r02 r03 (m / l)} := by
        rw [Submodule.span_le]
        intro w hw
        rcases hw with rfl | rfl
        · refine Submodule.mem_span_pair.mpr ⟨l, 0, ?_⟩
          funext i; fin_cases i <;> simp [chartP₁, chartP₂] <;> field_simp
        · refine Submodule.mem_span_pair.mpr ⟨0, l, ?_⟩
          funext i; fin_cases i <;> simp [chartP₁, chartP₂] <;> field_simp
      exact hsub hxu
    · have hsub : Submodule.span F {![l, 0, m * r12, m * r13], ![0, l, m * r02, m * r03]} ≤
          Submodule.span F {chartP₁ r12 r13 (m / l), chartP₂ r02 r03 (m / l)} := by
        rw [Submodule.span_le]
        intro w hw
        rcases hw with rfl | rfl
        · refine Submodule.mem_span_pair.mpr ⟨l, 0, ?_⟩
          funext i; fin_cases i <;> simp [chartP₁, chartP₂] <;> field_simp
        · refine Submodule.mem_span_pair.mpr ⟨0, l, ?_⟩
          funext i; fin_cases i <;> simp [chartP₁, chartP₂] <;> field_simp
      exact hsub hyu

/-- The polar part of the chart plane. -/
theorem chart_polar_decomp [CharP F 2] (r02 r03 r12 r13 μ : F) :
    polarPart (dyadMatrix (chartP₁ r12 r13 μ) (chartP₂ r02 r03 μ)) =
      polarPart (dyadMatrix (Pi.single 0 1) (Pi.single 1 1)) +
      μ • !![0, 0, r02, r03; 0, 0, r12, r13; r02, r12, 0, 0; r03, r13, 0, 0] +
      (μ ^ 2 * (r02 * r13 + r03 * r12)) • polarPart (dyadMatrix (Pi.single 2 1) (Pi.single 3 1)) := by
  have hc2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  ext i j
  fin_cases i <;> fin_cases j <;> simp [polarPart_apply, dyadMatrix, chartP₁, chartP₂] <;>
    first | ring1 | linear_combination (μ ^ 2 * r12 * r02) * hc2 |
      linear_combination (μ ^ 2 * r13 * r03) * hc2

end RegularSide

end OctonionRank
