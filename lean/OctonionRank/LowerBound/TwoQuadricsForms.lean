import OctonionRank.LowerBound.TwoQuadricsSupport

/-! Consequences of the support facts for the off-diagonal forms of the first diagonal block:
each form `ℓᵢⱼ` (`i ≠ j`) of `diag_entry_forms` is nonzero and vanishes at no more than three of
the ten square-root columns `rₜ`, since every four columns are independent. -/

namespace OctonionRank

open Module Classical

variable {F : Type*} [Field F] [CharP F 2] [IsAlgClosed F]

/-- A nonzero covector vanishes at no four of the square-root columns. -/
theorem twoQuadrics_r_four (P : RegularPairedData F) {l : Vec 4 F} (hl : l ≠ 0)
    (S : Finset (Fin 10)) (hS : S.card = 4) (hz : ∀ t ∈ S, dot l (P.r t) = 0) : False := by
  have hc : (fun k => l k ^ 2) ≠ 0 := by
    intro h
    apply hl
    funext k
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (congrFun h k)
  refine P.w_four hc S hS fun t ht => ?_
  have h := hz t ht
  have hsq : dot l (P.r t) ^ 2 = dot (fun k => l k ^ 2) (P.w t) := by
    rw [dot, sum_sq_char_two, dot]
    exact Finset.sum_congr rfl fun k _ => by rw [mul_pow, P.r_sq]
  rw [← hsq, h]
  ring

/-- A nonzero covector vanishes at no more than three square-root columns. -/
theorem twoQuadrics_zero_card_le_three (P : RegularPairedData F) {l : Vec 4 F} (hl : l ≠ 0) :
    (Finset.univ.filter fun t => dot l (P.r t) = 0).card ≤ 3 := by
  by_contra h
  push Not at h
  obtain ⟨S, hSsub, hS⟩ := Finset.exists_subset_card_eq (show 4 ≤ _ from h)
  exact twoQuadrics_r_four P hl S hS fun t ht => (Finset.mem_filter.mp (hSsub ht)).2

variable {d : Decomposition (zornTensor : Tensor 8 8 8 F) 18} {T : Finset (Fin 18)}

/-- Each off-diagonal form of the first diagonal block is nonzero and vanishes at no more than
three square-root columns. -/
theorem twoQuadrics_ell_support (h : ZornRegularTenFlatCanonical d T)
    (ℓ : Fin 4 → Fin 4 → Vec 4 F)
    (hℓ : ∀ i j, i ≠ j → ∀ t,
      dot ((regularTenFlatPairedData h).x t) ((regularTenFlatDiagonalFrames h).p₁ i) *
        dot ((regularTenFlatPairedData h).y' t) ((regularTenFlatDiagonalFrames h).q₁ j) =
        dot (ℓ i j) ((regularTenFlatPairedData h).r t) ^ 2)
    {i j : Fin 4} (hij : i ≠ j) :
    ℓ i j ≠ 0 ∧
      (Finset.univ.filter fun t => dot (ℓ i j) ((regularTenFlatPairedData h).r t) = 0).card ≤ 3 := by
  set P := regularTenFlatPairedData h
  set D := regularTenFlatDiagonalFrames h
  have hx : 7 ≤ (Finset.univ.filter fun t => ¬ dot (P.x t) (D.p₁ i) = 0).card := by
    convert twoQuadrics_x_support h i
  have hy : 7 ≤ (Finset.univ.filter fun t => ¬ dot (P.y' t) (D.q₁ j) = 0).card := by
    convert twoQuadrics_y_support h j
  let Zx := Finset.univ.filter fun t => dot (P.x t) (D.p₁ i) = 0
  let Zy := Finset.univ.filter fun t => dot (P.y' t) (D.q₁ j) = 0
  have hZx : Zx.card ≤ 3 := by
    have := Finset.card_filter_add_card_filter_not
      (s := Finset.univ) (fun t => dot (P.x t) (D.p₁ i) = 0)
    simp only [Finset.card_univ, Fintype.card_fin] at this
    change Zx.card + _ = 10 at this
    omega
  have hZy : Zy.card ≤ 3 := by
    have := Finset.card_filter_add_card_filter_not
      (s := Finset.univ) (fun t => dot (P.y' t) (D.q₁ j) = 0)
    simp only [Finset.card_univ, Fintype.card_fin] at this
    change Zy.card + _ = 10 at this
    omega
  have hsub : (Finset.univ.filter fun t => dot (ℓ i j) (P.r t) = 0) ⊆ Zx ∪ Zy := by
    intro t ht
    have h0 := (Finset.mem_filter.mp ht).2
    have hp := hℓ i j hij t
    rw [h0] at hp
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_eq_zero] at hp
    rcases hp with hp | hp
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
  have hne : ℓ i j ≠ 0 := by
    intro h0
    have hall : (Finset.univ.filter fun t => dot (ℓ i j) (P.r t) = 0) = Finset.univ := by
      apply Finset.filter_true_of_mem
      intro t _
      rw [h0]; simp [dot]
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [hall, Finset.card_univ, Fintype.card_fin] at this
    omega
  exact ⟨hne, twoQuadrics_zero_card_le_three P hne⟩

end OctonionRank
