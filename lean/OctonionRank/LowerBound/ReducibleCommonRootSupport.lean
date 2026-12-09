import OctonionRank.LowerBound.EightLabelCommonSupport

namespace OctonionRank

open Module

variable {F : Type*} [Field F] [CharP F 2] [IsAlgClosed F]

theorem zorn_first_pencil_on_ten_labels_has_double_roots
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (hA : ZornFiveIndependentNoSingularSix d.a) (hB : ZornFiveIndependentNoSingularSix d.b)
    (hC : ZornFiveIndependentNoSingularSix d.c)
    (D : Finset (Fin 18)) (hD : D.card = 10) (W : Submodule F (Vec 8 F)) (hW : finrank F W = 2)
    (hSing : TotallySingular W) (hWS : subspaceSupport d.a W ⊆ D)
    (y : Vec 8 F) (hy : y ≠ 0) (hy0 : zornNorm y = 0)
    (hyS : activeVectorLabels d.b y = Finset.univ \ D)
    (hEraseB : ∀ i ∈ D, finrank F (labelSpan (F := F) d.b (D.erase i)) = 7)
    (hEraseC : ∀ i ∈ D, finrank F (labelSpan (F := F) d.c (D.erase i)) = 7) :
    subspaceSupport d.a W = D ∧
      ∀ w ∈ W, w ≠ 0 → activeLabels d w ≠ D →
        (activeLabels d w).card = 8 ∧ finrank F (labelSpan (F := F) d.b (activeLabels d w)) = 6 ∧
          finrank F (labelSpan (F := F) d.c (activeLabels d w)) = 6 := by
  classical
  let U := subspaceSupport d.a W
  have hyA : (activeVectorLabels d.b y).card = 8 := by
    rw [hyS,Finset.card_sdiff_of_subset (Finset.subset_univ D),Finset.card_univ,Fintype.card_fin,hD]
  obtain ⟨hNoA,hNoB,hNoC⟩ := zorn_exclude_null_activities_all_modes d hA hB hC
  have hNoFiveSix (z : Vec 8 F) (hz : z ≠ 0) (hz0 : zornNorm z = 0) :
      (activeVectorLabels d.c z).card ≠ 5 ∧ (activeVectorLabels d.c z).card ≠ 6 :=
    ⟨(hNoC z hz hz0).1,(hNoC z hz hz0).2.1⟩
  have hvSub (w : Vec 8 F) (hw : w ∈ W) : activeLabels d w ⊆ U := fun i hi =>
    (mem_subspaceSupport _ _ _).mpr ⟨w,hw,(mem_activeLabels _ _ _).mp hi⟩
  have hMin (w : Vec 8 F) (hw : w ∈ W) (hwN : w ≠ 0) : 8 ≤ (activeLabels d w).card := by
    have hw0 := hSing w hw
    have hLow := zorn_nonzero_first_active_card_lower d hwN
    obtain ⟨h5,h6,h7⟩ := hNoA w hwN hw0
    have h4 : (activeLabels d w).card ≠ 4 := fun h =>
      zorn_short_eight_supports_intersect_of_no_five_six d hwN hy hw0 hy0 h hyA hNoFiveSix
        (by rw [hyS]; exact Finset.disjoint_left.mpr (fun i hi hj =>
          (Finset.mem_sdiff.mp hj).2 (hWS (hvSub w hw hi))))
    omega
  have hNine := zorn_null_pencil_support_ge_nine d W hW hSing hNoA hNoB hNoFiveSix
  change 9 ≤ U.card at hNine
  have hUp := Finset.card_le_card hWS
  change U.card ≤ D.card at hUp
  have hNotNine : U.card ≠ 9 := by
    intro hU
    have hRank (i : Fin 18) (hi : i ∈ U) : finrank F (labelSpan (F := F) d.b (U.erase i)) ≤ 6 := by
      obtain ⟨x,hx,hxN,he⟩ := pencil_exists_nonzero_root W hW (d.a i)
      have hSub : activeLabels d x ⊆ U.erase i := fun j hj => Finset.mem_erase.mpr
        ⟨fun h => (mem_activeLabels _ _ _).mp hj (h.symm ▸ he),hvSub x hx hj⟩
      have hEraseCard : (U.erase i).card = 8 := by rw [Finset.card_erase_of_mem hi,hU]
      have hAct := hMin x hx hxN
      have hEq := Finset.eq_of_subset_of_card_le hSub (by omega)
      have hEight := (zorn_null_eight_label_exact_ranks d x hxN (hSing x hx) (hEq.symm ▸ hEraseCard)).1
      rw [inputRows_rank,hEq] at hEight
      exact hEight.le
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < U.card by omega)
    have hRankU := finrank_labelSpan_le_of_erasures (F := F) d.b ∅ U 6 (Finset.disjoint_empty_left _)
      ⟨i,hi⟩ (fun j hj => by rw [Finset.empty_union]; exact hRank j hj) (by omega)
    rw [Finset.empty_union] at hRankU
    have hProper : U ⊂ D := Finset.ssubset_iff_subset_ne.mpr
      ⟨hWS,fun he => by rw [he,hD] at hU; omega⟩
    obtain ⟨j,hjD,hjU⟩ := Finset.exists_of_ssubset hProper
    have hSub : U ⊆ D.erase j := fun k hk => Finset.mem_erase.mpr ⟨fun h => hjU (h ▸ hk),hWS hk⟩
    have hCard : (D.erase j).card = 9 := by rw [Finset.card_erase_of_mem hjD,hD]
    have he := Finset.eq_of_subset_of_card_le hSub (by omega)
    rw [he,hEraseB j hjD] at hRankU
    omega
  have hUD : U = D := Finset.eq_of_subset_of_card_le hWS (by omega)
  refine ⟨hUD,fun w hw hwN hProper => ?_⟩
  let S := activeLabels d w
  have hSD : S ⊆ D := fun i hi => hUD ▸ hvSub w hw hi
  have hLow := hMin w hw hwN
  change 8 ≤ S.card at hLow
  have hStrict : S ⊂ D := Finset.ssubset_iff_subset_ne.mpr ⟨hSD,hProper⟩
  have hUpper := Finset.card_lt_card hStrict
  have hNotNineS : S.card ≠ 9 := by
    intro hS
    obtain ⟨j,hjD,hjS⟩ := Finset.exists_of_ssubset hStrict
    have hSub : S ⊆ D.erase j := fun k hk => Finset.mem_erase.mpr ⟨fun h => hjS (h ▸ hk),hSD hk⟩
    have hCard : (D.erase j).card = 9 := by rw [Finset.card_erase_of_mem hjD,hD]
    have hEq := Finset.eq_of_subset_of_card_le hSub (by omega)
    have hSlice := firstSlice_active_rank_lower d w
    rw [firstSlice_zorn_rank_at_null hwN (hSing w hw),inputRows_rank,outputColumns_rank] at hSlice
    change finrank F (labelSpan (F := F) d.c S) + finrank F (labelSpan (F := F) d.b S) ≤ 4+S.card at hSlice
    rw [hEq,hEraseB j hjD,hEraseC j hjD,hCard] at hSlice
    omega
  have hEight : S.card = 8 := by omega
  obtain ⟨hBRank,hCRank⟩ := zorn_null_eight_label_exact_ranks d w hwN (hSing w hw) hEight
  rw [inputRows_rank] at hBRank
  rw [outputColumns_rank] at hCRank
  exact ⟨hEight,hBRank,hCRank⟩

theorem zorn_output_null_eight_label_second_span_rank
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (z : Vec 8 F)
    (hz : z ≠ 0) (hz0 : zornNorm z = 0) (hz8 : (activeVectorLabels d.c z).card = 8) :
    finrank F (labelSpan (F := F) d.b (activeVectorLabels d.c z)) = 6 := by
  let D := d.toZornTrilinear.swapSecondThird.toCoordinate
  have hAct : activeVectorLabels D.b (polarDualCoordinates z) = activeVectorLabels d.c z :=
    (zorn_output_coordinate_supports d 0 z).2
  have hz' : polarDualCoordinates z ≠ 0 := fun h => by
    have he := congrArg polarDualCoordinates h
    rw [polarDualCoordinates_involutive] at he
    exact hz (he.trans polarDualCoordinatesLinear.map_zero)
  have h := (zorn_second_null_eight_label_exact_ranks D hz' (by rwa [zornNorm_polarDualCoordinates])
    (hAct.symm ▸ hz8)).2
  rw [hAct] at h
  change finrank F (labelSpan (F := F) (fun i => polarDualCoordinatesLinear (d.b i))
    (activeVectorLabels d.c z)) = 6 at h
  rwa [finrank_labelSpan_unchanged_of_injective _ _ polarDualCoordinatesLinear
    (Function.LeftInverse.injective polarDualCoordinates_involutive)] at h

set_option maxHeartbeats 700000 in
theorem zorn_reducible_two_pair_first_roots_are_double
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (hA : ZornFiveIndependentNoSingularSix d.a) (hB : ZornFiveIndependentNoSingularSix d.b)
    (hC : ZornFiveIndependentNoSingularSix d.c)
    (E : Finset (Fin 18)) (hE : ZornSixLabelCircuit d.a E)
    (p q x : Vec 8 F) (hp : p ∈ labelKernel d.a E) (hq : q ∈ labelKernel d.a E)
    (hx : x ∈ labelKernel d.a E) (hxN : x ≠ 0)
    (hp0 : zornNorm p = 0) (hq0 : zornNorm q = 0) (hx0 : zornNorm x = 0)
    (hpq : zornPolar p q = 1) (hpx : zornPolar p x = 0) (hqx : zornPolar q x = 0)
    (hFrame : ∀ w ∈ labelKernel d.a E, ∃ a b c : F, w = a • p + b • q + c • x)
    [DecidableEq F] :
    let S := activeLabels d x
    let D := Finset.univ \ S
    let P := labelKernel d.a S
    S.card = 8 ∧ finrank F P = 2 ∧ TotallySingular P ∧ (∀ w ∈ P, zornPolar x w = 0) ∧
    (∀ i ∈ D, finrank F (labelSpan (F := F) d.b (D.erase i)) = 7 ∧
      finrank F (labelSpan (F := F) d.c (D.erase i)) = 7) ∧
    subspaceSupport d.a P = D ∧
      ∀ w ∈ P, w ≠ 0 → activeLabels d w ≠ D →
        (activeLabels d w).card = 8 ∧ finrank F (labelSpan (F := F) d.b (activeLabels d w)) = 6 ∧
          finrank F (labelSpan (F := F) d.c (activeLabels d w)) = 6 := by
  classical
  dsimp only
  let S := activeLabels d x
  let D := Finset.univ \ S
  let P := labelKernel d.a S
  let L := Finset.univ \ E
  let A := L.filter fun i => dot (d.a i) p = 0 ∧ dot (d.a i) x = 0
  let B := L.filter fun i => dot (d.a i) q = 0 ∧ dot (d.a i) x = 0
  obtain ⟨hS,hCover,hAc,hBc,hBRank,hCRank,y₁,y₂,z₁,z₂,hy₁,hy₂,hz₁,hz₂,hy₁S,hy₂S,hz₁S,hz₂S,hYR,hZR⟩ :=
    zorn_reducible_two_pair_root_data d hA hB hC E hE p q x hp hq hx hxN hp0 hq0 hx0 hpq hpx hqx hFrame
  change ((E ∪ A) ∪ B) = D at hCover
  have hEA : Disjoint E A := Finset.disjoint_left.mpr (fun i hi h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 hi)
  have hEB : Disjoint E B := Finset.disjoint_left.mpr (fun i hi h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 hi)
  have hReg : zornNorm (p+q) ≠ 0 := by simp [zornNorm_add,hp0,hq0,hpq]
  obtain ⟨_,hNotAll⟩ := zorn_six_circuit_reducible_frame_evaluations d E hE p q x hp hq hx hReg hFrame
  have hDis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    obtain ⟨hiL,hiP,hiX⟩ := Finset.mem_filter.mp hi
    have hiQ := (Finset.mem_filter.mp hj).2.1
    rcases hNotAll i (Finset.mem_sdiff.mp hiL).2 with h | h | h
    · exact h hiP
    · exact h hiQ
    · exact h hiX
  have hEraseC := two_group_double_roots_no_essential_opposite_label d.b d.c (labelKernel d.b S)
    E A B hE.1 hAc hBc hEA hEB hDis y₁ y₂ hy₁ hy₂ hy₁S hy₂S hYR
    (fun y hy hy0 h8 => (zorn_second_null_eight_label_exact_ranks d hy0
      (active_second_kernel_totallySingular d hxN y hy) h8).2) (fun T hT => (hC.five T hT).ge) hCRank
  have hEraseB := two_group_double_roots_no_essential_opposite_label d.c d.b (labelKernel d.c S)
    E A B hE.1 hAc hBc hEA hEB hDis z₁ z₂ hz₁ hz₂ hz₁S hz₂S hZR
    (fun z hz hz0 h8 => zorn_output_null_eight_label_second_span_rank d z hz0
      (active_output_kernel_totallySingular d hxN z hz) h8) (fun T hT => (hB.five T hT).ge) hBRank
  rw [hCover] at hBRank hCRank hEraseB hEraseC
  obtain ⟨hP,hPnull,hPolar,y,z,hyN,_,hy0,_,hyS,_,_,_,_⟩ := zorn_eight_label_common_support_inputs d hA hB hC
    x hxN hx0 hS hBRank hCRank
  have hD : D.card = 10 := by
    change (Finset.univ \ S).card = 10
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,hS]
  have hDisj : Finset.univ \ D = S := by
    ext i
    simp [D]
  have hyD : activeVectorLabels d.b y = Finset.univ \ D := hyS.trans hDisj.symm
  exact ⟨hS,hP,hPnull,hPolar,fun i hi => ⟨hEraseB i hi,hEraseC i hi⟩,
    zorn_first_pencil_on_ten_labels_has_double_roots d hA hB hC D hD P hP hPnull
    (subspaceSupport_labelKernel_subset d.a S) y hyN hy0 hyD hEraseB hEraseC⟩

end OctonionRank
