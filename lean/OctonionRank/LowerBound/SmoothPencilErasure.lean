import OctonionRank.LowerBound.EightLabelSlices

namespace OctonionRank

open Module

variable {F : Type*} [Field F] [CharP F 2] [IsAlgClosed F]

/-- The last pencil obstruction once the geometry supplies the two pure pairs
and the forbidden small supports. All sets refer to positions of the same
ordinary decomposition. -/
theorem smooth_pencil_erasure_contradiction
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (x : Vec 8 F) (hx : x ≠ 0) (hxq : zornNorm x = 0)
    (S E A B : Finset (Fin 18)) (hS : S = activeLabels d x) (hSCard : S.card = 8)
    (hE : E.card = 6) (hPure : (A ∪ B).card = 4)
    (hDis : Disjoint E (A ∪ B))
    (hComp : Finset.univ \ S = E ∪ (A ∪ B))
    (Y : Submodule F (Vec 8 F)) (hY : Y = labelKernel d.b S)
    (hMin : ∀ y ∈ Y, y ≠ 0 → 8 ≤ (activeVectorLabels d.b y).card)
    (hPair : ∀ y ∈ Y, y ≠ 0 →
      (activeVectorLabels d.b y ∩ A).Nonempty ∧ (activeVectorLabels d.b y ∩ B).Nonempty)
    (hFirst : ∀ U : Finset (Fin 18),
      5 ≤ (U ∩ E).card → (U ∩ A).Nonempty → (U ∩ B).Nonempty →
        7 ≤ finrank F (labelSpan (F := F) d.a U))
    (hThird : 5 ≤ finrank F (labelSpan (F := F) d.c E))
    (hNoOutput : ∀ Z : Submodule F (Vec 8 F), finrank F Z = 2 → TotallySingular Z →
      9 ≤ (subspaceSupport d.c Z).card) :
    False := by
  classical
  let P := A ∪ B
  let D := E ∪ P
  have hP : P.card = 4 := hPure
  have hD : D.card = 10 := by
    change (E ∪ P).card = 10
    rw [Finset.card_union_of_disjoint hDis, hE, hP]
  have hRank := zorn_null_eight_label_exact_ranks d x hx hxq (hS ▸ hSCard)
  rw [← hS] at hRank
  have hYDim : finrank F Y = 2 := by
    rw [hY, hS]
    apply active_second_kernel_finrank
    rw [← hS]
    exact hRank.1
  have hSing : TotallySingular Y := by
    rw [hY, hS]
    exact active_second_kernel_totallySingular d hx
  have hSupports (y : Vec 8 F) (hy : y ∈ Y) : activeVectorLabels d.b y ⊆ D := by
    change activeVectorLabels d.b y ⊆ E ∪ (A ∪ B)
    rw [← hComp]
    intro i hi
    rw [hY] at hy
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hiS => ?_⟩
    exact (mem_activeVectorLabels _ _ _).mp hi ((mem_labelKernel _ _ _).mp hy i hiS)
  have hBound (U : Finset (Fin 18)) (hU : U ⊆ D) :
      U.card ≤ (U ∩ E).card + (U ∩ P).card := by
    have he : U = (U ∩ E) ∪ (U ∩ P) := by
      ext i
      have hI (hi : i ∈ U) : i ∈ E ∨ i ∈ P := Finset.mem_union.mp (hU hi)
      simp only [Finset.mem_union, Finset.mem_inter]
      exact ⟨fun hi => (hI hi).elim (fun he => Or.inl ⟨hi, he⟩) (fun hp => Or.inr ⟨hi, hp⟩),
        fun h => h.elim And.left And.left⟩
    calc
      U.card = ((U ∩ E) ∪ (U ∩ P)).card := congrArg Finset.card he
      _ ≤ _ := Finset.card_union_le _ _
  have hErased (i : Fin 18) (hi : i ∈ P) :
      finrank F (labelSpan (F := F) d.c (D.erase i)) ≤ 6 := by
    obtain ⟨y, hy, hyn, hz⟩ := pencil_exists_nonzero_root Y hYDim (d.b i)
    let U := activeVectorLabels d.b y
    have hUD : U ⊆ D := hSupports y hy
    have hNot : i ∉ U := fun h => (mem_activeVectorLabels _ _ _).mp h hz
    have hErase : U ⊆ D.erase i := by
      intro j hj
      refine Finset.mem_erase.mpr ⟨?_, hUD hj⟩
      rintro rfl
      exact hNot hj
    have hiD : i ∈ D := Finset.mem_union.mpr (Or.inr hi)
    have hDe : (D.erase i).card = 9 := by rw [Finset.card_erase_of_mem hiD, hD]
    have hUP : U ∩ P ⊆ P.erase i := by
      intro j hj
      refine Finset.mem_erase.mpr ⟨?_, (Finset.mem_inter.mp hj).2⟩
      rintro rfl
      exact hNot (Finset.mem_inter.mp hj).1
    have hPBound : (U ∩ P).card ≤ 3 := by
      have h := Finset.card_le_card hUP
      rwa [Finset.card_erase_of_mem hi, hP] at h
    have hEbound := hBound U hUD
    have h8 : 8 ≤ U.card := hMin y hy hyn
    obtain ⟨hPA, hPB⟩ := hPair y hy hyn
    have hSeven := hFirst U (by omega) hPA hPB
    have hn8 : U.card ≠ 8 := by
      intro he
      have hr : finrank F (labelSpan (F := F) d.a U) = 6 :=
        (zorn_second_null_eight_label_exact_ranks d hyn (hSing y hy) he).1
      omega
    have hNine : U.card = 9 := by
      have hb := Finset.card_le_card hErase
      omega
    have hEq := Finset.eq_of_subset_of_card_le hErase (hDe.trans hNine.symm).le
    rw [← hEq]
    have hSylv := zorn_second_null_active_rank_le d hyn (hSing y hy)
    change finrank F (labelSpan (F := F) d.a U) +
      finrank F (labelSpan (F := F) d.c U) ≤ 4 + U.card at hSylv
    omega
  have hThirdFull : 6 ≤ finrank F (labelSpan (F := F) d.c D) :=
    (zorn_opposing_eight_label_ranks d D (by omega)).2
  have hSecond : finrank F (labelSpan (F := F) d.b S) < 8 := by
    rw [← inputRows_rank]
    omega
  obtain ⟨Z, hZdim, hZsing, hZsupp⟩ :=
    output_pencil_of_four_erasures d E P S hDis hP hComp hSecond hThird hThirdFull hErased
  have hIncl : subspaceSupport d.c Z ⊆ S := by
    intro i hi
    obtain ⟨z, hz, hne⟩ := (mem_subspaceSupport _ _ _).mp hi
    exact hZsupp z hz ((mem_activeVectorLabels _ _ _).mpr hne)
  have hU := Finset.card_le_card hIncl
  have hL := hNoOutput Z hZdim hZsing
  omega

end OctonionRank
