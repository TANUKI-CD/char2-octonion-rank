import OctonionRank.LowerBound.RegularTenFlatSides

/-! Under six-label independence the four factors of each nonlocal label in a canonical
regular ten-label flat are nonzero. A vanishing block would put the label's coefficient in
the four-dimensional span of the local labels supported on the complementary block, so
five coefficients would be dependent. -/

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

/-- A coefficient supported on a coordinate block spanned by four independent local
coefficients contradicts six-label independence. -/
theorem block_support_contradiction (v : Fin 18 → Vec 8 F) (S4 : Finset (Fin 18))
    (hS4 : S4.card = 4) (hrank : finrank F (labelSpan (F := F) v S4) = 4) (B : Fin 4 → Fin 8)
    (hsupp : ∀ s ∈ S4, ∀ j, j ∉ Set.range B → v s j = 0) {t : Fin 18} (ht : t ∉ S4)
    (htsupp : ∀ j, j ∉ Set.range B → v t j = 0)
    (hsix : ∀ I : Finset (Fin 18), I.card = 6 → finrank F (labelSpan (F := F) v I) = 6) : False := by
  classical
  let V4 := Submodule.span F (Set.range fun k : Fin 4 => (Pi.single (B k) 1 : Vec 8 F))
  have hmemV (w : Vec 8 F) (hw : ∀ j, j ∉ Set.range B → w j = 0) : w ∈ V4 := by
    have : w = ∑ j, w j • (Pi.single j 1 : Vec 8 F) := by
      funext i; simp [Finset.sum_apply, Pi.single_apply]
    rw [this]
    apply Submodule.sum_mem
    intro j _
    by_cases hj : j ∈ Set.range B
    · obtain ⟨k, rfl⟩ := hj
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    · rw [hw j hj, zero_smul]; exact Submodule.zero_mem _
  have hV4 : finrank F V4 ≤ 4 := by
    have := finrank_range_le_card (R := F) (b := fun k : Fin 4 => (Pi.single (B k) 1 : Vec 8 F))
    exact this.trans (by simp)
  have hle : labelSpan (F := F) v S4 ≤ V4 := by
    rw [labelSpan, Submodule.span_le]
    rintro _ ⟨s, hs, rfl⟩
    exact hmemV _ (hsupp s hs)
  have heq : labelSpan (F := F) v S4 = V4 := Submodule.eq_of_le_of_finrank_le hle (hV4.trans hrank.symm.le)
  have htmem : v t ∈ labelSpan (F := F) v S4 := by rw [heq]; exact hmemV _ htsupp
  have hins : labelSpan (F := F) v (insert t S4) = labelSpan v S4 := by
    rw [labelSpan_insert, sup_eq_left.mpr (Submodule.span_le.mpr
      (Set.singleton_subset_iff.mpr htmem))]
  obtain ⟨w, hw⟩ : ∃ w : Fin 18, w ∉ insert t S4 := by
    by_contra! h0
    have : (Finset.univ : Finset (Fin 18)) ⊆ insert t S4 := fun x _ => h0 x
    have := Finset.card_le_card this
    rw [Finset.card_insert_of_notMem ht, hS4] at this
    simp at this
  have h6 := hsix (insert w (insert t S4)) (by
    rw [Finset.card_insert_of_notMem hw, Finset.card_insert_of_notMem ht, hS4])
  rw [labelSpan_insert, hins] at h6
  have h1 := Submodule.finrank_add_le_finrank_add_finrank (labelSpan (F := F) v S4)
    (Submodule.span F {v w})
  have h2 : finrank F (Submodule.span F {v w}) ≤ 1 :=
    (finrank_span_le_card ({v w} : Set (Vec 8 F))).trans (by simp)
  omega

theorem not_mem_range_lastIndex {j : Fin 8} (hj : j ∉ Set.range regularTenFlatLastIndex) :
    j.val < 4 ∧ ∃ k, regularTenFlatFirstIndex k = j := by
  fin_cases j <;> simp_all [regularTenFlatLastIndex, regularTenFlatFirstIndex, Fin.exists_fin_succ]
  all_goals first
    | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩
    | exact absurd ⟨0, rfl⟩ hj | exact absurd ⟨1, rfl⟩ hj | exact absurd ⟨2, rfl⟩ hj
    | exact absurd ⟨3, rfl⟩ hj

theorem not_mem_range_firstIndex {j : Fin 8} (hj : j ∉ Set.range regularTenFlatFirstIndex) :
    4 ≤ j.val ∧ ∃ k, regularTenFlatLastIndex k = j := by
  fin_cases j <;> simp_all [regularTenFlatLastIndex, regularTenFlatFirstIndex, Fin.exists_fin_succ]
  all_goals first
    | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩
    | exact absurd ⟨0, rfl⟩ hj | exact absurd ⟨1, rfl⟩ hj | exact absurd ⟨2, rfl⟩ hj
    | exact absurd ⟨3, rfl⟩ hj

section Canonical

variable {d : Decomposition (zornTensor : Tensor 8 8 8 F) 18} {T : Finset (Fin 18)}

theorem regularTenFlat_label_not_local [CharP F 2] (h : ZornRegularTenFlatCanonical d T)
    (i : Fin 10) : T.orderEmbOfFin h.2.1 i ∉ regularTenFlatFirstLocal d ∧
      T.orderEmbOfFin h.2.1 i ∉ regularTenFlatLastLocal d := by
  have hT := Finset.orderEmbOfFin_mem T h.2.1 i
  constructor
  · intro hl
    exact (Finset.mem_sdiff.mp (regularTenFlat_firstLocal_subset h hl)).2 hT
  · intro hl
    exact (Finset.mem_sdiff.mp (regularTenFlat_lastLocal_subset h hl)).2 hT

theorem regularTenFlat_factors_ne_zero [CharP F 2] (h : ZornRegularTenFlatCanonical d T)
    (i : Fin 10) :
    (regularTenFlatPairedData h).x i ≠ 0 ∧ (regularTenFlatPairedData h).y i ≠ 0 ∧
      (regularTenFlatPairedData h).x' i ≠ 0 ∧ (regularTenFlatPairedData h).y' i ≠ 0 := by
  obtain ⟨hA, hB, -, hbA, hcA, hbB, hcB⟩ := regularTenFlat_local_cards h
  obtain ⟨hn0, hn7⟩ := regularTenFlat_label_not_local h i
  refine ⟨fun h0 => ?_, fun h0 => ?_, fun h0 => ?_, fun h0 => ?_⟩
  · apply block_support_contradiction d.b _ hB hbB regularTenFlatLastIndex
      (fun s hs j hj => (regularTenFlat_lastLocal_support h hs j (not_mem_range_lastIndex hj).1).1)
      hn7 _ (fun I hI => (h.1 I hI).2.1)
    intro j hj
    obtain ⟨k, rfl⟩ := (not_mem_range_lastIndex hj).2
    exact congrFun h0 k
  · apply block_support_contradiction d.c _ hA hcA regularTenFlatFirstIndex
      (fun s hs j hj => (regularTenFlat_firstLocal_support h hs j (not_mem_range_firstIndex hj).1).2)
      hn0 _ (fun I hI => (h.1 I hI).2.2)
    intro j hj
    obtain ⟨k, rfl⟩ := (not_mem_range_firstIndex hj).2
    exact congrFun h0 k
  · apply block_support_contradiction d.b _ hA hbA regularTenFlatFirstIndex
      (fun s hs j hj => (regularTenFlat_firstLocal_support h hs j (not_mem_range_firstIndex hj).1).1)
      hn0 _ (fun I hI => (h.1 I hI).2.1)
    intro j hj
    obtain ⟨k, rfl⟩ := (not_mem_range_firstIndex hj).2
    exact congrFun h0 k
  · apply block_support_contradiction d.c _ hB hcB regularTenFlatLastIndex
      (fun s hs j hj => (regularTenFlat_lastLocal_support h hs j (not_mem_range_lastIndex hj).1).2)
      hn7 _ (fun I hI => (h.1 I hI).2.2)
    intro j hj
    obtain ⟨k, rfl⟩ := (not_mem_range_lastIndex hj).2
    exact congrFun h0 k

end Canonical

end OctonionRank
