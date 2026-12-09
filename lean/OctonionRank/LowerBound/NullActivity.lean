import OctonionRank.LowerBound.SixLabelCircuit

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

theorem zorn_null_five_active_impossible_of_five_independent {r : ℕ}
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) r)
    (hFiveB : ∀ S : Finset (Fin r), S.card = 5 → finrank F (labelSpan (F := F) d.b S) = 5)
    (hFiveC : ∀ S : Finset (Fin r), S.card = 5 → finrank F (labelSpan (F := F) d.c S) = 5)
    (x : Vec 8 F) (hx : x ≠ 0) (hxq : zornNorm x = 0) :
    (activeLabels d x).card ≠ 5 := by
  intro h
  have hRank := firstSlice_active_rank_lower d x
  rw [firstSlice_zorn_rank_at_null hx hxq,outputColumns_rank,inputRows_rank,
    hFiveB _ h,hFiveC _ h,h] at hRank
  omega

theorem zorn_null_six_active_impossible_of_no_singular_six_circuit {r : ℕ}
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) r)
    (hFiveB : ∀ S : Finset (Fin r), S.card = 5 → finrank F (labelSpan (F := F) d.b S) = 5)
    (hFiveC : ∀ S : Finset (Fin r), S.card = 5 → finrank F (labelSpan (F := F) d.c S) = 5)
    (hNoSingB : ∀ S : Finset (Fin r), ZornSixLabelCircuit d.b S → ¬ TotallySingular (labelKernel d.b S))
    (x : Vec 8 F) (hx : x ≠ 0) (hxq : zornNorm x = 0) :
    (activeLabels d x).card ≠ 6 := by
  intro h
  obtain ⟨⟨hCirc,hSing⟩,_⟩ := zorn_six_active_null_gives_opposing_singular_circuits d hFiveB hFiveC x hx hxq h
  exact hNoSingB _ hCirc hSing

theorem zorn_null_seven_active_impossible_of_singular_three_support
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (hFiveB : ∀ S : Finset (Fin 18), S.card = 5 → finrank F (labelSpan (F := F) d.b S) = 5)
    (hFiveC : ∀ S : Finset (Fin 18), S.card = 5 → finrank F (labelSpan (F := F) d.c S) = 5)
    (hSupportB : ∀ W : Submodule F (Vec 8 F), finrank F W = 3 → TotallySingular W →
      12 ≤ (subspaceSupport d.b W).card)
    (hSupportC : ∀ W : Submodule F (Vec 8 F), finrank F W = 3 → TotallySingular W →
      12 ≤ (subspaceSupport d.c W).card)
    (x : Vec 8 F) (hx : x ≠ 0) (hxq : zornNorm x = 0) :
    (activeLabels d x).card ≠ 7 := by
  intro h
  let S := activeLabels d x
  change S.card = 7 at h
  have hOpp (v : Fin 18 → Vec 8 F)
      (hFive : ∀ I : Finset (Fin 18), I.card = 5 → finrank F (labelSpan (F := F) v I) = 5)
      (hSing : TotallySingular (labelKernel v S))
      (hSupport : ∀ W : Submodule F (Vec 8 F), finrank F W = 3 → TotallySingular W →
        12 ≤ (subspaceSupport v W).card) :
      6 ≤ finrank F (labelSpan (F := F) v S) := by
    obtain ⟨T,hTS,hT⟩ := Finset.exists_subset_card_eq (show 5 ≤ S.card by omega)
    have hLow := Submodule.finrank_mono (labelSpan_mono (F := F) v hTS)
    rw [hFive T hT] at hLow
    by_contra! hHigh
    have hDim := labelKernel_finrank v S
    have hLarge := hSupport (labelKernel v S) (by omega) hSing
    have hSmall := Finset.card_le_card (subspaceSupport_labelKernel_subset v S)
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S),Finset.card_univ,Fintype.card_fin,h] at hSmall
    omega
  have hB := hOpp d.b hFiveB (active_second_kernel_totallySingular d hx) hSupportB
  have hC := hOpp d.c hFiveC (active_output_kernel_totallySingular d hx) hSupportC
  have hRank := firstSlice_active_rank_lower d x
  change (outputColumns d S).rank + (inputRows d S).rank ≤ (firstSlice zornTensor x).rank + S.card at hRank
  rw [firstSlice_zorn_rank_at_null hx hxq,outputColumns_rank,inputRows_rank,h] at hRank
  omega

theorem zorn_null_seven_active_impossible_of_no_singular_six_circuit {r : ℕ}
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) r)
    (hFiveB : ∀ S : Finset (Fin r), S.card = 5 → finrank F (labelSpan (F := F) d.b S) = 5)
    (hFiveC : ∀ S : Finset (Fin r), S.card = 5 → finrank F (labelSpan (F := F) d.c S) = 5)
    (hNoSingB : ∀ S : Finset (Fin r), ZornSixLabelCircuit d.b S → ¬ TotallySingular (labelKernel d.b S))
    (hNoSingC : ∀ S : Finset (Fin r), ZornSixLabelCircuit d.c S → ¬ TotallySingular (labelKernel d.c S))
    (x : Vec 8 F) (hx : x ≠ 0) (hxq : zornNorm x = 0) :
    (activeLabels d x).card ≠ 7 := by
  classical
  intro h
  let S := activeLabels d x
  change S.card = 7 at h
  obtain ⟨T,hTS,hT⟩ := Finset.exists_subset_card_eq (show 6 ≤ S.card by omega)
  have hOpp (v : Fin r → Vec 8 F)
      (hFive : ∀ I : Finset (Fin r), I.card = 5 → finrank F (labelSpan (F := F) v I) = 5)
      (hNoSing : ∀ I : Finset (Fin r), ZornSixLabelCircuit v I → ¬ TotallySingular (labelKernel v I))
      (hSing : TotallySingular (labelKernel v S)) :
      6 ≤ finrank F (labelSpan (F := F) v S) := by
    by_contra! hHigh
    have hDelete (i : Fin r) (hi : i ∈ T) :
        finrank F (labelSpan (F := F) v (T.erase i)) = 5 :=
      hFive _ (by rw [Finset.card_erase_of_mem hi,hT])
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
    have hl := Submodule.finrank_mono (labelSpan_mono (F := F) v (Finset.erase_subset i T))
    have hh := Submodule.finrank_mono (labelSpan_mono (F := F) v hTS)
    rw [hDelete i hi] at hl
    have hRank : finrank F (labelSpan (F := F) v T) = 5 := by omega
    have hEq : labelKernel v S = labelKernel v T := by
      apply Submodule.eq_of_le_of_finrank_le
      · intro y hy
        apply (mem_labelKernel _ _ _).mpr
        exact fun j hj => (mem_labelKernel _ _ _).mp hy j (hTS hj)
      · have hDimS := labelKernel_finrank v S
        have hDimT := labelKernel_finrank v T
        omega
    exact hNoSing T ⟨hT,hRank,hDelete⟩ (hEq ▸ hSing)
  have hB := hOpp d.b hFiveB hNoSingB (active_second_kernel_totallySingular d hx)
  have hC := hOpp d.c hFiveC hNoSingC (active_output_kernel_totallySingular d hx)
  have hR := firstSlice_active_rank_lower d x
  change (outputColumns d S).rank + (inputRows d S).rank ≤ (firstSlice zornTensor x).rank + S.card at hR
  rw [firstSlice_zorn_rank_at_null hx hxq, outputColumns_rank,inputRows_rank,h] at hR
  omega

theorem no_totally_singular_six_circuits_of_smoothness {r : ℕ}
    (u : Fin r → Vec 8 F)
    (hSmooth : ∀ S : Finset (Fin r), ZornSixLabelCircuit u S →
      ∀ x ∈ labelKernel u S, x ≠ 0 → zornNorm x = 0 → ∃ y ∈ labelKernel u S, zornPolar x y ≠ 0)
    (S : Finset (Fin r)) (hCirc : ZornSixLabelCircuit u S) : ¬ TotallySingular (labelKernel u S) := by
  intro hSing
  have hRank := hCirc.2.1
  have hDim := labelKernel_finrank u S
  have hNe : labelKernel u S ≠ ⊥ := by
    intro h
    rw [h,finrank_bot] at hDim
    omega
  obtain ⟨x,hx,hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hNe
  obtain ⟨y,hy,hn⟩ := hSmooth S hCirc x hx hx0 (hSing x hx)
  exact hn (zornPolar_eq_zero_of_totallySingular hSing hx hy)

theorem zorn_null_activities_excluded_of_smooth_opposing_circuits {r : ℕ}
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) r)
    (hFiveB : ∀ S : Finset (Fin r), S.card = 5 → finrank F (labelSpan (F := F) d.b S) = 5)
    (hFiveC : ∀ S : Finset (Fin r), S.card = 5 → finrank F (labelSpan (F := F) d.c S) = 5)
    (hSmoothB : ∀ S : Finset (Fin r), ZornSixLabelCircuit d.b S →
      ∀ x ∈ labelKernel d.b S, x ≠ 0 → zornNorm x = 0 →
        ∃ y ∈ labelKernel d.b S, zornPolar x y ≠ 0)
    (hSmoothC : ∀ S : Finset (Fin r), ZornSixLabelCircuit d.c S →
      ∀ x ∈ labelKernel d.c S, x ≠ 0 → zornNorm x = 0 →
        ∃ y ∈ labelKernel d.c S, zornPolar x y ≠ 0)
    (x : Vec 8 F) (hx : x ≠ 0) (hxq : zornNorm x = 0) :
    (activeLabels d x).card ≠ 5 ∧ (activeLabels d x).card ≠ 6 ∧ (activeLabels d x).card ≠ 7 := by
  have hB := no_totally_singular_six_circuits_of_smoothness d.b hSmoothB
  have hC := no_totally_singular_six_circuits_of_smoothness d.c hSmoothC
  exact ⟨zorn_null_five_active_impossible_of_five_independent d hFiveB hFiveC x hx hxq,
    zorn_null_six_active_impossible_of_no_singular_six_circuit d hFiveB hFiveC hB x hx hxq,
    zorn_null_seven_active_impossible_of_no_singular_six_circuit d hFiveB hFiveC hB hC x hx hxq⟩

end OctonionRank
