import OctonionRank.LowerBound.RegularTenFlatDiagMinors
import OctonionRank.LowerBound.SixWiseFlatShortPairs

/-! Support facts for the first diagonal block.  The output covector of a first-local label,
read as a second-mode input, is active on that label only among the eight local labels.  It is
not short, since a short second input meets the short first support of `e₇`, so it has at least
eight active labels.  Hence the block coordinate `p₁ᵢ · xₜ` is nonzero for at least seven of the
ten flat labels, and likewise `q₁ⱼ · y'ₜ`.  Consequently every off-diagonal form `ℓᵢⱼ` of
`diag_entry_forms` vanishes at no more than three of the square-root columns. -/

namespace OctonionRank

open Module

variable {F : Type*} [Field F] [CharP F 2] [IsAlgClosed F]
variable {d : Decomposition (zornTensor : Tensor 8 8 8 F) 18} {T : Finset (Fin 18)}

omit [CharP F 2] [IsAlgClosed F] in
theorem twoQuadrics_e7_ne_zero : (Pi.single 7 1 : Vec 8 F) ≠ 0 := by
  intro h
  have := congrFun h 7
  simp at this

omit [IsAlgClosed F] in
theorem twoQuadrics_firstLocal_b_ne_zero (h : ZornRegularTenFlatCanonical d T) {s : Fin 18}
    (hs : s ∈ regularTenFlatFirstLocal d) : d.b s ≠ 0 ∧ d.c s ≠ 0 := by
  have hD := regularTenFlat_firstLocal_dual h hs hs
  simp only [↓reduceIte] at hD
  constructor
  · intro h0; rw [h0] at hD; simp [dot] at hD
  · intro h0; rw [h0] at hD; simp [dot] at hD

omit [IsAlgClosed F] in
/-- Last-local second and output vectors pair to zero with first-local ones. -/
theorem twoQuadrics_last_first_dot (h : ZornRegularTenFlatCanonical d T) {s u : Fin 18}
    (hs : s ∈ regularTenFlatFirstLocal d) (hu : u ∈ regularTenFlatLastLocal d) :
    dot (d.b u) (d.c s) = 0 ∧ dot (d.c u) (d.b s) = 0 := by
  constructor
  · rw [regularTenFlat_dot_first_block (fun k hk => (regularTenFlat_firstLocal_support h hs k hk).2)]
    have hz : ∀ k, d.b u (regularTenFlatFirstIndex k) = 0 := fun k =>
      (regularTenFlat_lastLocal_support h hu _ (regularTenFlatFirstIndex_lt k)).1
    simp [dot, hz]
  · rw [regularTenFlat_dot_first_block (fun k hk => (regularTenFlat_firstLocal_support h hs k hk).1)]
    have hz : ∀ k, d.c u (regularTenFlatFirstIndex k) = 0 := fun k =>
      (regularTenFlat_lastLocal_support h hu _ (regularTenFlatFirstIndex_lt k)).2
    simp [dot, hz]

/-- A first-local output vector, as a second-mode input, has at least eight active labels. -/
theorem twoQuadrics_c_active_ge_eight (h : ZornRegularTenFlatCanonical d T) {s : Fin 18}
    (hs : s ∈ regularTenFlatFirstLocal d) : 8 ≤ (activeVectorLabels d.b (d.c s)).card := by
  classical
  by_contra hlt
  push Not at hlt
  have hy := (twoQuadrics_firstLocal_b_ne_zero h hs).2
  have hq := SixWiseFlat.zorn_second_null_of_card_lt d hlt
  have h4 := SixWiseFlat.zorn_sixWise_null_second_card d h.1 hy hq (by omega)
  have hL : (activeLabels d (Pi.single 7 1 : Vec 8 F)).card = 4 := (regularTenFlat_local_cards h).2.1
  obtain ⟨hmeet, -⟩ := SixWiseFlat.zorn_short_first_second_meet d h.1 twoQuadrics_e7_ne_zero hy hL h4
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (activeLabels d (Pi.single 7 1 : Vec 8 F) ∩
    activeVectorLabels d.b (d.c s)).card)
  rw [Finset.mem_inter] at hu
  exact (mem_activeVectorLabels _ _ _).1 hu.2 (twoQuadrics_last_first_dot h hs hu.1).1

/-- A first-local second vector, as an output-mode input, has at least eight active labels. -/
theorem twoQuadrics_b_active_ge_eight (h : ZornRegularTenFlatCanonical d T) {s : Fin 18}
    (hs : s ∈ regularTenFlatFirstLocal d) : 8 ≤ (activeVectorLabels d.c (d.b s)).card := by
  classical
  by_contra hlt
  push Not at hlt
  have hz := (twoQuadrics_firstLocal_b_ne_zero h hs).1
  have hq := SixWiseFlat.zorn_third_null_of_card_lt d hlt
  have h4 := SixWiseFlat.zorn_sixWise_null_third_card d h.1 hz hq (by omega)
  have hL : (activeLabels d (Pi.single 7 1 : Vec 8 F)).card = 4 := (regularTenFlat_local_cards h).2.1
  obtain ⟨hmeet, -⟩ := SixWiseFlat.zorn_short_first_third_meet d h.1 twoQuadrics_e7_ne_zero hz hL h4
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (activeLabels d (Pi.single 7 1 : Vec 8 F) ∩
    activeVectorLabels d.c (d.b s)).card)
  rw [Finset.mem_inter] at hu
  exact (mem_activeVectorLabels _ _ _).1 hu.2 (twoQuadrics_last_first_dot h hs hu.1).2

omit [CharP F 2] [IsAlgClosed F] in
/-- Counting: an active set of size at least eight inside one local label and the flat. -/
theorem twoQuadrics_flat_count (h : ZornRegularTenFlatCanonical d T) (A : Finset (Fin 18))
    (hA : 8 ≤ A.card) (s : Fin 18) (B : Finset (Fin 10))
    (hsub : ∀ u ∈ A, u = s ∨ ∃ t ∈ B, u = T.orderEmbOfFin h.2.1 t) : 7 ≤ B.card := by
  classical
  have hS : A ⊆ insert s (B.map (T.orderEmbOfFin h.2.1).toEmbedding) := by
    intro u hu
    rcases hsub u hu with rfl | ⟨t, ht, rfl⟩
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ ht)
  have := (Finset.card_le_card hS).trans (Finset.card_insert_le _ _)
  rw [Finset.card_map] at this
  omega

omit [CharP F 2] [IsAlgClosed F] in
theorem twoQuadrics_mem_flat (h : ZornRegularTenFlatCanonical d T) {u : Fin 18} (hu : u ∈ T) :
    ∃ t, u = T.orderEmbOfFin h.2.1 t := by
  have : u ∈ Set.range (T.orderEmbOfFin h.2.1) := by
    rw [Finset.range_orderEmbOfFin]; exact hu
  obtain ⟨t, ht⟩ := this
  exact ⟨t, ht.symm⟩

open Classical in
/-- The block coordinate `p₁ᵢ · xₜ` is nonzero on at least seven flat labels. -/
theorem twoQuadrics_x_support (h : ZornRegularTenFlatCanonical d T) (i : Fin 4) :
    7 ≤ (Finset.univ.filter fun t =>
      dot ((regularTenFlatPairedData h).x t) ((regularTenFlatDiagonalFrames h).p₁ i) ≠ 0).card := by
  classical
  set σ := (regularTenFlatFirstLocal d).orderEmbOfFin (regularTenFlat_local_cards h).1
  have hs : σ i ∈ regularTenFlatFirstLocal d := Finset.orderEmbOfFin_mem _ _ i
  refine twoQuadrics_flat_count h _ (twoQuadrics_c_active_ge_eight h hs) (σ i) _ ?_
  intro u hu
  have hu' := (mem_activeVectorLabels _ _ _).1 hu
  by_cases huT : u ∈ T
  · obtain ⟨t, rfl⟩ := twoQuadrics_mem_flat h huT
    refine Or.inr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    rw [regularTenFlat_dot_first_block
      (fun k hk => (regularTenFlat_firstLocal_support h hs k hk).2)] at hu'
    exact hu'
  · rcases regularTenFlat_not_mem_flat h huT with h0 | h7
    · left
      by_contra hne
      have hD := regularTenFlat_firstLocal_dual h h0 hs
      rw [if_neg hne] at hD
      exact hu' ((mul_eq_zero.mp hD).resolve_left ((mem_regularTenFlatFirstLocal _).1 h0))
    · exact absurd (twoQuadrics_last_first_dot h hs h7).1 hu'

open Classical in
/-- The block coordinate `q₁ⱼ · y'ₜ` is nonzero on at least seven flat labels. -/
theorem twoQuadrics_y_support (h : ZornRegularTenFlatCanonical d T) (j : Fin 4) :
    7 ≤ (Finset.univ.filter fun t =>
      dot ((regularTenFlatPairedData h).y' t) ((regularTenFlatDiagonalFrames h).q₁ j) ≠ 0).card := by
  classical
  set σ := (regularTenFlatFirstLocal d).orderEmbOfFin (regularTenFlat_local_cards h).1
  have hs : σ j ∈ regularTenFlatFirstLocal d := Finset.orderEmbOfFin_mem _ _ j
  refine twoQuadrics_flat_count h _ (twoQuadrics_b_active_ge_eight h hs) (σ j) _ ?_
  intro u hu
  have hu' := (mem_activeVectorLabels _ _ _).1 hu
  by_cases huT : u ∈ T
  · obtain ⟨t, rfl⟩ := twoQuadrics_mem_flat h huT
    refine Or.inr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    rw [regularTenFlat_dot_first_block
      (fun k hk => (regularTenFlat_firstLocal_support h hs k hk).1)] at hu'
    exact hu'
  · rcases regularTenFlat_not_mem_flat h huT with h0 | h7
    · left
      by_contra hne
      have hD := regularTenFlat_firstLocal_dual h hs h0
      rw [if_neg (Ne.symm hne)] at hD
      apply hu'
      rw [dot_comm']
      exact (mul_eq_zero.mp hD).resolve_left ((mem_regularTenFlatFirstLocal _).1 hs)
    · exact absurd (twoQuadrics_last_first_dot h hs h7).2 hu'

end OctonionRank
