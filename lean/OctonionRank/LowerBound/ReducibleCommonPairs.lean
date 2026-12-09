import OctonionRank.LowerBound.PairRootClasses
import OctonionRank.LowerBound.ReducibleCommonRootSupport

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

theorem two_group_double_root_erasures
    (b c : Fin 18 → Vec 8 F) (W : Submodule F (Vec 8 F))
    (E A B : Finset (Fin 18)) (hE : E.card = 6) (hA : A.card = 2) (hB : B.card = 2)
    (hEA : Disjoint E A) (hEB : Disjoint E B) (hAB : Disjoint A B)
    (v w : Vec 8 F) (hv : v ∈ W) (hw : w ∈ W)
    (hvS : activeVectorLabels b v = E ∪ A) (hwS : activeVectorLabels b w = E ∪ B) [DecidableEq F]
    (hRoot : ∀ t ∈ E.image (fun i => dot (b i) v / dot (b i) w),
      (E.filter (fun i => dot (b i) v / dot (b i) w = t)).card = 2)
    (hSlice : ∀ x ∈ W, x ≠ 0 → (activeVectorLabels b x).card = 8 →
      finrank F (labelSpan (F := F) c (activeVectorLabels b x)) = 6) :
    let D := (E ∪ A) ∪ B
    let root (i : Fin 18) := dot (b i) v / dot (b i) w
    ∀ i ∈ D, (rootPair D A B root i).card = 2 ∧
       finrank F (labelSpan (F := F) c (D \ rootPair D A B root i)) = 6 ∧
       ∃ x ∈ W, x ≠ 0 ∧ activeVectorLabels b x = D \ rootPair D A B root i := by
  classical
  dsimp only
  let D := (E ∪ A) ∪ B
  let root (i : Fin 18) := dot (b i) v / dot (b i) w
  have hD : D.card = 10 := by
    change ((E ∪ A) ∪ B).card = 10
    have hDis : Disjoint (E ∪ A) B := hEB.sup_left hAB
    rw [Finset.card_union_of_disjoint hDis,Finset.card_union_of_disjoint hEA,hE,hA,hB]
  have hED : E ⊆ D := fun i hi => Finset.mem_union_left _ (Finset.mem_union_left _ hi)
  have hAcut : D \ A = E ∪ B := by
    ext i
    change i ∈ ((E ∪ A) ∪ B) \ A ↔ i ∈ E ∪ B
    by_cases hi : i ∈ A
    · have hiE : i ∉ E := fun h => Finset.disjoint_left.mp hEA h hi
      have hiB := Finset.disjoint_left.mp hAB hi
      simp [hi,hiE,hiB]
    · simp [hi]
  have hBcut : D \ B = E ∪ A := by
    ext i
    change i ∈ ((E ∪ A) ∪ B) \ B ↔ i ∈ E ∪ A
    by_cases hi : i ∈ B
    · have hiE : i ∉ E := fun h => Finset.disjoint_left.mp hEB h hi
      have hiA := Finset.disjoint_left.mp hAB.symm hi
      simp [hi,hiE,hiA]
    · simp [hi]
  have hRank (x : Vec 8 F) (hx : x ∈ W) (hxS : (activeVectorLabels b x).card = 8) :
      x ≠ 0 ∧ finrank F (labelSpan (F := F) c (activeVectorLabels b x)) = 6 := by
    obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < (activeVectorLabels b x).card by omega)
    have hxN : x ≠ 0 := fun h => (mem_activeVectorLabels _ _ _).mp hj (by simp [h,dot])
    exact ⟨hxN,hSlice x hx hxN hxS⟩
  intro i hi
  change (rootPair D A B root i).card = 2 ∧ finrank F (labelSpan (F := F) c (D \ rootPair D A B root i)) = 6 ∧
    ∃ x ∈ W, x ≠ 0 ∧ activeVectorLabels b x = D \ rootPair D A B root i
  obtain ⟨hPairA,hPairB,hPairE⟩ := root_pair_computation E A B root hEA hEB hAB i
  rcases Finset.mem_union.mp hi with h | hiB
  · rcases Finset.mem_union.mp h with hiE | hiA
    · rw [hPairE hiE]
      let t := root i
      let J := E.filter fun j => root j = t
      have hJ : J.card = 2 := hRoot t (Finset.mem_image_of_mem root hiE)
      have hJE : J ⊆ E := Finset.filter_subset _ _
      have ht : t ≠ 0 := div_ne_zero
        ((mem_activeVectorLabels _ _ _).mp (hvS.symm ▸ Finset.mem_union_left A hiE))
        ((mem_activeVectorLabels _ _ _).mp (hwS.symm ▸ Finset.mem_union_left B hiE))
      let z := v - t • w
      have hzS : activeVectorLabels b z = D \ J :=
        two_group_input_support_at_ratio b E E A B (fun _ h => h) hEA hAB v w hvS hwS t ht
      have hzW := W.sub_mem hv (W.smul_mem t hw)
      obtain ⟨hzN,hzRank⟩ := hRank z hzW (by
        rw [hzS,Finset.card_sdiff_of_subset (hJE.trans hED),hD,hJ])
      rw [hzS] at hzRank
      exact ⟨hJ,hzRank,z,hzW,hzN,hzS⟩
    · rw [hPairA hiA,hAcut,← hwS]
      obtain ⟨hwN,hwR⟩ := hRank w hw (by rw [hwS,Finset.card_union_of_disjoint hEB,hE,hB])
      exact ⟨hA,hwR,w,hw,hwN,rfl⟩
  · rw [hPairB hiB,hBcut,← hvS]
    obtain ⟨hvN,hvR⟩ := hRank v hv (by rw [hvS,Finset.card_union_of_disjoint hEA,hE,hA])
    exact ⟨hB,hvR,v,hv,hvN,rfl⟩

variable [CharP F 2] [IsAlgClosed F]

set_option maxHeartbeats 700000 in
theorem zorn_two_pair_root_partitions_agree
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (hB : ZornFiveIndependentNoSingularSix d.b) (hC : ZornFiveIndependentNoSingularSix d.c)
    (x : Vec 8 F) (hx : x ≠ 0)
    (E A B : Finset (Fin 18)) (hE : E.card = 6) (hAs : A.card = 2) (hBs : B.card = 2)
    (hEA : Disjoint E A) (hEB : Disjoint E B) (hAB : Disjoint A B)
    (P : Submodule F (Vec 8 F)) (hP : finrank F P = 2) (hSupport : subspaceSupport d.a P = (E ∪ A) ∪ B)
    (hRoots : ∀ w ∈ P, w ≠ 0 → activeLabels d w ≠ (E ∪ A) ∪ B →
      (activeLabels d w).card = 8 ∧ finrank F (labelSpan (F := F) d.b (activeLabels d w)) = 6 ∧
        finrank F (labelSpan (F := F) d.c (activeLabels d w)) = 6)
    (hErase : ∀ i ∈ (E ∪ A) ∪ B, finrank F (labelSpan (F := F) d.b (((E ∪ A) ∪ B).erase i)) = 7 ∧
      finrank F (labelSpan (F := F) d.c (((E ∪ A) ∪ B).erase i)) = 7)
    (y₁ y₂ z₁ z₂ : Vec 8 F)
    (hy₁ : y₁ ∈ labelKernel d.b (activeLabels d x)) (hy₂ : y₂ ∈ labelKernel d.b (activeLabels d x))
    (hz₁ : z₁ ∈ labelKernel d.c (activeLabels d x)) (hz₂ : z₂ ∈ labelKernel d.c (activeLabels d x))
    (hy₁S : activeVectorLabels d.b y₁ = E ∪ A) (hy₂S : activeVectorLabels d.b y₂ = E ∪ B)
    (hz₁S : activeVectorLabels d.c z₁ = E ∪ A) (hz₂S : activeVectorLabels d.c z₂ = E ∪ B) [DecidableEq F]
    (hYR : ∀ t ∈ E.image (fun i => dot (d.b i) y₁ / dot (d.b i) y₂),
      (E.filter (fun i => dot (d.b i) y₁ / dot (d.b i) y₂ = t)).card = 2)
    (hZR : ∀ t ∈ E.image (fun i => dot (d.c i) z₁ / dot (d.c i) z₂),
      (E.filter (fun i => dot (d.c i) z₁ / dot (d.c i) z₂ = t)).card = 2) :
    let D := (E ∪ A) ∪ B
    let yRoot (i : Fin 18) := dot (d.b i) y₁ / dot (d.b i) y₂
    let zRoot (i : Fin 18) := dot (d.c i) z₁ / dot (d.c i) z₂
    ∀ i ∈ D, rootPair D A B yRoot i = rootPair D A B zRoot i ∧
      ∃ w ∈ P, w ≠ 0 ∧ D \ activeLabels d w = rootPair D A B yRoot i := by
  classical
  dsimp only
  let D := (E ∪ A) ∪ B
  let yRoot (i : Fin 18) := dot (d.b i) y₁ / dot (d.b i) y₂
  let zRoot (i : Fin 18) := dot (d.c i) z₁ / dot (d.c i) z₂
  have hD : D.card = 10 := by
    change ((E ∪ A) ∪ B).card = 10
    have hDis : Disjoint (E ∪ A) B := hEB.sup_left hAB
    rw [Finset.card_union_of_disjoint hDis,Finset.card_union_of_disjoint hEA,hE,hAs,hBs]
  have hYPairs := two_group_double_root_erasures d.b d.c (labelKernel d.b (activeLabels d x))
    E A B hE hAs hBs hEA hEB hAB y₁ y₂ hy₁ hy₂ hy₁S hy₂S hYR
    (fun y hy hy0 h8 => (zorn_second_null_eight_label_exact_ranks d hy0
      (active_second_kernel_totallySingular d hx y hy) h8).2)
  have hZPairs := two_group_double_root_erasures d.c d.b (labelKernel d.c (activeLabels d x))
    E A B hE hAs hBs hEA hEB hAB z₁ z₂ hz₁ hz₂ hz₁S hz₂S hZR
    (fun z hz hz0 h8 => zorn_output_null_eight_label_second_span_rank d z hz0
      (active_output_kernel_totallySingular d hx z hz) h8)
  intro i hi
  obtain ⟨w,hw,hwN,hiRoot⟩ := pencil_exists_nonzero_root P hP (d.a i)
  have hiNot : i ∉ activeLabels d w := fun h => (mem_activeLabels _ _ _).mp h hiRoot
  have hActSub : activeLabels d w ⊆ D := by
    intro j hj
    have hJ := (mem_subspaceSupport _ _ _).mpr ⟨w,hw,(mem_activeLabels _ _ _).mp hj⟩
    rw [hSupport] at hJ
    exact hJ
  obtain ⟨hw8,hwB,hwC⟩ := hRoots w hw hwN (fun h => hiNot (h.symm ▸ hi))
  let J := D \ activeLabels d w
  have hiJ : i ∈ J := Finset.mem_sdiff.mpr ⟨hi,hiNot⟩
  have hJ : J.card = 2 := by
    change (D \ activeLabels d w).card = 2
    rw [Finset.card_sdiff_of_subset hActSub,hD,hw8]
  have hCut : D \ J = activeLabels d w := by
    ext j
    by_cases h : j ∈ activeLabels d w
    · have hd := hActSub h
      simp [J,h,hd]
    · simp [J,h]
  have hYr : J = rootPair D A B yRoot i := rank_six_pair_cut_matches_root_pair d.c D A B yRoot hD
    (fun k hk => (hYPairs k hk).1) (fun k hk => (hYPairs k hk).2.1) (fun k hk => (hErase k hk).2)
    (fun T _ hT => (hC.five T hT).ge) J hJ Finset.sdiff_subset (by rw [hCut]; exact hwC) i hiJ
  have hZr : J = rootPair D A B zRoot i := rank_six_pair_cut_matches_root_pair d.b D A B zRoot hD
    (fun k hk => (hZPairs k hk).1) (fun k hk => (hZPairs k hk).2.1) (fun k hk => (hErase k hk).1)
    (fun T _ hT => (hB.five T hT).ge) J hJ Finset.sdiff_subset (by rw [hCut]; exact hwB) i hiJ
  exact ⟨hYr.symm.trans hZr,w,hw,hwN,hYr⟩

theorem zorn_reducible_two_pair_has_common_root_partition
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (hA : ZornFiveIndependentNoSingularSix d.a) (hB : ZornFiveIndependentNoSingularSix d.b)
    (hC : ZornFiveIndependentNoSingularSix d.c)
    (E : Finset (Fin 18)) (hE : ZornSixLabelCircuit d.a E)
    (p q x : Vec 8 F) (hp : p ∈ labelKernel d.a E) (hq : q ∈ labelKernel d.a E)
    (hx : x ∈ labelKernel d.a E) (hxN : x ≠ 0)
    (hp0 : zornNorm p = 0) (hq0 : zornNorm q = 0) (hx0 : zornNorm x = 0)
    (hpq : zornPolar p q = 1) (hpx : zornPolar p x = 0) (hqx : zornPolar q x = 0)
    (hFrame : ∀ w ∈ labelKernel d.a E, ∃ a b c : F, w = a • p + b • q + c • x) [DecidableEq F] :
    let L := Finset.univ \ E
    let A := L.filter fun i => dot (d.a i) p = 0 ∧ dot (d.a i) x = 0
    let B := L.filter fun i => dot (d.a i) q = 0 ∧ dot (d.a i) x = 0
    let D := (E ∪ A) ∪ B
    let S := activeLabels d x
    let P := labelKernel d.a S
    ∃ y₁ y₂ z₁ z₂ : Vec 8 F,
      y₁ ∈ labelKernel d.b S ∧ y₂ ∈ labelKernel d.b S ∧ z₁ ∈ labelKernel d.c S ∧ z₂ ∈ labelKernel d.c S ∧
      activeVectorLabels d.b y₁ = E ∪ A ∧ activeVectorLabels d.b y₂ = E ∪ B ∧
      activeVectorLabels d.c z₁ = E ∪ A ∧ activeVectorLabels d.c z₂ = E ∪ B ∧
      ∀ i ∈ D,
        let first := rootPair D A B (fun j => dot (d.b j) y₁ / dot (d.b j) y₂) i
        let second := rootPair D A B (fun j => dot (d.c j) z₁ / dot (d.c j) z₂) i
        first = second ∧ ∃ w ∈ P, w ≠ 0 ∧ D \ activeLabels d w = first := by
  classical
  dsimp only
  let L := Finset.univ \ E
  let A := L.filter fun i => dot (d.a i) p = 0 ∧ dot (d.a i) x = 0
  let B := L.filter fun i => dot (d.a i) q = 0 ∧ dot (d.a i) x = 0
  let D := (E ∪ A) ∪ B
  let S := activeLabels d x
  let P := labelKernel d.a S
  obtain ⟨_,hCover,hAc,hBc,_,_,y₁,y₂,z₁,z₂,hy₁,hy₂,hz₁,hz₂,hy₁S,hy₂S,hz₁S,hz₂S,hYR,hZR⟩ :=
    zorn_reducible_two_pair_root_data d hA hB hC E hE p q x hp hq hx hxN hp0 hq0 hx0 hpq hpx hqx hFrame
  obtain ⟨_,hP,_,_,hErase,hSupport,hRoots⟩ := zorn_reducible_two_pair_first_roots_are_double d hA hB hC E hE
    p q x hp hq hx hxN hp0 hq0 hx0 hpq hpx hqx hFrame
  change D = Finset.univ \ S at hCover
  change subspaceSupport d.a P = Finset.univ \ S at hSupport
  rw [← hCover] at hSupport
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
  have hRoots' (w : Vec 8 F) (hw : w ∈ P) (hwN : w ≠ 0) (hwD : activeLabels d w ≠ D) :
      (activeLabels d w).card = 8 ∧ finrank F (labelSpan (F := F) d.b (activeLabels d w)) = 6 ∧
        finrank F (labelSpan (F := F) d.c (activeLabels d w)) = 6 :=
    hRoots w hw hwN (hCover ▸ hwD)
  change ∀ i ∈ Finset.univ \ S, finrank F (labelSpan (F := F) d.b ((Finset.univ \ S).erase i)) = 7 ∧
    finrank F (labelSpan (F := F) d.c ((Finset.univ \ S).erase i)) = 7 at hErase
  rw [← hCover] at hErase
  refine ⟨y₁,y₂,z₁,z₂,hy₁,hy₂,hz₁,hz₂,hy₁S,hy₂S,hz₁S,hz₂S,?_⟩
  exact zorn_two_pair_root_partitions_agree d hB hC x hxN E A B hE.1 hAc hBc hEA hEB hDis
    P hP hSupport hRoots' hErase
    y₁ y₂ z₁ z₂ hy₁ hy₂ hz₁ hz₂ hy₁S hy₂S hz₁S hz₂S hYR hZR

end OctonionRank
