import OctonionRank.LowerBound.PairedQuadricConeGraphMain

/-! Choice of a ruling chart for a cone side: all non-vertex nodes and the exceptional ruling
become finite. -/

namespace OctonionRank

open Module Matrix Polynomial Finset Classical

variable {F : Type*} [Field F]

namespace ConeNodes

variable (N : ConeNodes F)

theorem transform_alpha [CharP F 2] (γ : F) (j : Fin 4) :
    (N.transform γ).α j = ![γ ^ 2 * N.α 0 + N.α 1 + γ, N.α 0, N.α 3, N.α 2 + γ ^ 2 * N.α 3] j := by
  have he : (Pi.single 0 1 : Fin 4 → F) = chartLin γ (Pi.single 0 1) := by
    funext i; fin_cases i <;> simp [chartLin, Pi.single_apply]
  show chartL γ N.L (Pi.single 0 1) j = _
  rw [he, chartL_apply]
  fin_cases j <;> simp [α, Pi.single_apply]

theorem exists_chart_graph [CharP F 2] [IsAlgClosed F] :
    ∃ γ : F, let N' := N.transform γ
      N'.α 3 ≠ 0 ∧ (∀ t, N'.w t 2 ≠ 0) ∧ Function.Injective N'.nx ∧
      (∀ t, N'.A.eval (N'.nx t) ≠ 0) ∧ (∀ z, N'.A.eval z = 0 → N'.B.eval z ≠ 0) ∧ N'.P10 ≠ 0 := by
  choose s hs using fun t => IsAlgClosed.exists_pow_nat_eq (N.w t 3 / N.w t 2) (by norm_num : 0 < 2)
  obtain ⟨s₀, hs₀⟩ := IsAlgClosed.exists_pow_nat_eq (N.α 2 / N.α 3) (by norm_num : 0 < 2)
  obtain ⟨γ, hγ⟩ := Infinite.exists_notMem_finset (insert s₀ (univ.image s))
  simp only [mem_insert, mem_image, mem_univ, true_and, not_or, not_exists] at hγ
  obtain ⟨hγ0, hγs⟩ := hγ
  refine ⟨γ, (N.transform γ).cone_graph ?_ ?_⟩
  · intro t
    show (chartLin γ (N.w t)) 2 ≠ 0 ∨ ((chartLin γ (N.w t)) 2 = 0 ∧ (chartLin γ (N.w t)) 3 = 0)
    simp only [chartLin_apply, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons,
      Matrix.head_cons]
    by_cases hc : N.w t 2 = 0
    · rw [hc, mul_zero, add_zero]
      by_cases hd : N.w t 3 = 0
      · exact Or.inr ⟨hd, rfl⟩
      · exact Or.inl hd
    · left
      intro h0
      apply hγs t
      have h1 : γ ^ 2 = N.w t 3 / N.w t 2 := by
        field_simp; linear_combination (norm := char2_ring) h0
      have h2 : (γ - s t) ^ 2 = 0 := by
        rw [sub_sq', h1, hs]; char2_ring
      exact (sub_eq_zero.mp (pow_eq_zero_iff (by norm_num) |>.mp h2)).symm
  · rw [transform_alpha, transform_alpha]
    simp only [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
    by_cases h3 : N.α 3 = 0
    · rw [h3, mul_zero, add_zero]
      by_cases h2 : N.α 2 = 0
      · exact Or.inl ⟨rfl, h2⟩
      · exact Or.inr h2
    · right
      intro h0
      apply hγ0
      have h1 : γ ^ 2 = N.α 2 / N.α 3 := by
        field_simp; linear_combination (norm := char2_ring) h0
      have h2 : (γ - s₀) ^ 2 = 0 := by
        rw [sub_sq', h1, hs₀]; char2_ring
      exact sub_eq_zero.mp (pow_eq_zero_iff (by norm_num) |>.mp h2)

end ConeNodes

end OctonionRank
