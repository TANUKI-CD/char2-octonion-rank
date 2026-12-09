import OctonionRank.LowerBound.PairedLabelCharts

namespace OctonionRank

open Module

variable {F : Type*} [Field F] [CharP F 2] [IsAlgClosed F]

omit [CharP F 2] [IsAlgClosed F] in
private theorem zorn_trilinear_zero_of_termwise_vanishing
    {r : ℕ} (d : ZornTrilinearDecomposition F r) (x y z : Vec 8 F)
    (h : ∀ i, zornPolar (d.a i) x = 0 ∨ zornPolar (d.b i) y = 0 ∨ zornPolar (d.c i) z = 0) :
    zornPolar (zorn x y) z = 0 := by
  rw [d.law]
  apply Finset.sum_eq_zero
  intro i _
  rcases h i with ha | hb | hc
  · rw [ha,zero_mul,zero_mul]
  · rw [hb,mul_zero,zero_mul]
  · rw [hc,mul_zero]

omit [CharP F 2] in
private theorem group_generator_zero_contraction
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (p x y z : Vec 8 F) (hp : p ≠ 0) (hInd : ∀ s : F, x ≠ s • p)
    (hp0 : zornNorm p = 0) (hx0 : zornNorm x = 0) (hpx : zornPolar p x = 0)
    (G : Finset (Fin 18)) (hP : Disjoint G (activeLabels d p)) (hX : Disjoint G (activeLabels d x))
    (hY : activeVectorLabels d.b y ⊆ G) (hZ : activeVectorLabels d.c z ⊆ G) :
    ∀ w, zornPolar (zorn w y) (polarDualCoordinates z) = 0 := by
  let K := Finset.univ \ G
  have hPK : activeLabels d p ⊆ K := fun i hi =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun hg => Finset.disjoint_left.mp hP hg hi⟩
  have hXK : activeLabels d x ⊆ K := fun i hi =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun hg => Finset.disjoint_left.mp hX hg hi⟩
  have hYK : y ∈ labelKernel d.b K := (mem_labelKernel _ _ _).mpr (fun i hi => by
    by_contra hn
    exact (Finset.mem_sdiff.mp hi).2 (hY ((mem_activeVectorLabels _ _ _).mpr hn)))
  have hZK : z ∈ labelKernel d.c K := (mem_labelKernel _ _ _).mpr (fun i hi => by
    by_contra hn
    exact (Finset.mem_sdiff.mp hi).2 (hZ ((mem_activeVectorLabels _ _ _).mpr hn)))
  intro w
  rw [zornPolar_symm,zornPolar_eq_dot_polarDual,polarDualCoordinates_involutive]
  simpa only [dot,mul_comm] using
    zorn_pencil_opposing_kernels_contract_zero d p x hp hInd hp0 hx0 hpx K hPK hXK w y z hYK hZK

set_option maxHeartbeats 2200000 in
theorem zorn_reducible_six_circuit_frame_impossible
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (hA : ZornFiveIndependentNoSingularSix d.a) (hB : ZornFiveIndependentNoSingularSix d.b)
    (hC : ZornFiveIndependentNoSingularSix d.c)
    (E : Finset (Fin 18)) (hE : ZornSixLabelCircuit d.a E)
    (p q x : Vec 8 F) (hp : p ∈ labelKernel d.a E) (hq : q ∈ labelKernel d.a E)
    (hx : x ∈ labelKernel d.a E) (hxN : x ≠ 0)
    (hp0 : zornNorm p = 0) (hq0 : zornNorm q = 0) (hx0 : zornNorm x = 0)
    (hpq : zornPolar p q = 1) (hpx : zornPolar p x = 0) (hqx : zornPolar q x = 0)
    (hFrame : ∀ w ∈ labelKernel d.a E, ∃ a b c : F, w = a • p + b • q + c • x) :
    False := by
  classical
  let S := activeLabels d x
  let L := Finset.univ \ E
  let A := L.filter fun i => dot (d.a i) p = 0 ∧ dot (d.a i) x = 0
  let B := L.filter fun i => dot (d.a i) q = 0 ∧ dot (d.a i) x = 0
  let D := (E ∪ A) ∪ B
  let P := labelKernel d.a S
  let Y := labelKernel d.b S
  let Zc := labelKernel d.c S
  let pd := LinearEquiv.ofInvolutive (polarDualCoordinatesLinear (F := F)) polarDualCoordinates_involutive
  let Z := Zc.map pd.toLinearMap
  let dt := d.toZornTrilinear
  have hReg : zornNorm (p+q) ≠ 0 := by simp [zornNorm_add,hp0,hq0,hpq]
  obtain ⟨hEZero,hNoZero⟩ := zorn_six_circuit_reducible_frame_evaluations d E hE p q x hp hq hx hReg hFrame
  obtain ⟨hS,hCover,hAs,hBs,hRankB,hRankC,y₁,y₂,z₁,z₂,hy₁,hy₂,hz₁,hz₂,hy₁S,hy₂S,hz₁S,hz₂S,hYR,hZR⟩ :=
    zorn_reducible_two_pair_root_data d hA hB hC E hE p q x hp hq hx hxN hp0 hq0 hx0 hpq hpx hqx hFrame
  change S.card = 8 at hS
  change A.card = 2 at hAs
  change B.card = 2 at hBs
  change finrank F (labelSpan (F := F) d.b D) = 7 at hRankB
  change finrank F (labelSpan (F := F) d.c D) = 7 at hRankC
  change D = Finset.univ \ S at hCover
  have hD : D.card = 10 := by
    rw [hCover,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,hS]
  have hEA : Disjoint E A := Finset.disjoint_left.mpr (fun i hi h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 hi)
  have hEB : Disjoint E B := Finset.disjoint_left.mpr (fun i hi h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 hi)
  have hDis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    obtain ⟨hiL,hiP,hiX⟩ := Finset.mem_filter.mp hi
    have hiQ := (Finset.mem_filter.mp hj).2.1
    rcases hNoZero i (Finset.mem_sdiff.mp hiL).2 with h | h | h
    · exact h hiP
    · exact h hiQ
    · exact h hiX
  obtain ⟨_,hP,hPN,hPX,hErase,hSupport,hPRootRank⟩ := zorn_reducible_two_pair_first_roots_are_double
    d hA hB hC E hE p q x hp hq hx hxN hp0 hq0 hx0 hpq hpx hqx hFrame
  change subspaceSupport d.a P = Finset.univ \ S at hSupport
  rw [← hCover] at hSupport
  have hEar (i : Fin 18) (hi : i ∈ D) :
      finrank F (labelSpan (F := F) d.b (D.erase i)) = 7 ∧ finrank F (labelSpan (F := F) d.c (D.erase i)) = 7 := by
    rw [hCover]
    exact hErase i (hCover ▸ hi)
  have hPRel := zorn_two_pair_root_partitions_agree d hB hC x hxN E A B hE.1 hAs hBs hEA hEB hDis
    P hP hSupport (fun w hw hw0 hn => hPRootRank w hw hw0 (hCover ▸ hn)) hEar
    y₁ y₂ z₁ z₂ hy₁ hy₂ hz₁ hz₂ hy₁S hy₂S hz₁S hz₂S hYR hZR
  let yr (i : Fin 18) := dot (d.b i) y₁ / dot (d.b i) y₂
  let zr (i : Fin 18) := dot (d.c i) z₁ / dot (d.c i) z₂
  have hYRoots := two_group_double_root_erasures d.b d.a Y E A B hE.1 hAs hBs hEA hEB hDis
    y₁ y₂ hy₁ hy₂ hy₁S hy₂S hYR (fun y hy hy0 h8 => (zorn_second_null_eight_label_exact_ranks d hy0
      (active_second_kernel_totallySingular d hxN y hy) h8).1)
  have hZRoots := two_group_double_root_erasures d.c d.b Zc E A B hE.1 hAs hBs hEA hEB hDis
    z₁ z₂ hz₁ hz₂ hz₁S hz₂S hZR (fun z hz hz0 h8 => zorn_output_null_eight_label_second_span_rank
      d z hz0 (active_output_kernel_totallySingular d hxN z hz) h8)
  obtain ⟨e,he⟩ := root_pair_chart_fin_five D A B yr hD (fun i hi => (hYRoots i hi).1)
  let cuts (i : Fin 5) : Finset (Fin 18) := {(e (i,0)).1,(e (i,1)).1}
  have hRootsP (i : Fin 5) : ∃ w ∈ P, w ≠ 0 ∧ D \ activeLabels d w = cuts i := by
    obtain ⟨_,w,hw,hwN,heq⟩ := hPRel (e (i,0)).1 (e (i,0)).2
    exact ⟨w,hw,hwN,heq.trans (he i)⟩
  have hRootsY (i : Fin 5) : ∃ w ∈ Y, w ≠ 0 ∧ activeVectorLabels d.b w = D \ cuts i := by
    obtain ⟨_,_,w,hw,hwN,hAct⟩ := hYRoots (e (i,0)).1 (e (i,0)).2
    exact ⟨w,hw,hwN,by rwa [he i] at hAct⟩
  have hRootsZ (i : Fin 5) : ∃ w ∈ Zc, w ≠ 0 ∧ activeVectorLabels d.c w = D \ cuts i := by
    obtain ⟨_,_,w,hw,hwN,hAct⟩ := hZRoots (e (i,0)).1 (e (i,0)).2
    have hAgree := (hPRel (e (i,0)).1 (e (i,0)).2).1
    exact ⟨w,hw,hwN,by rwa [← hAgree,he i] at hAct⟩
  have hCutA (i : Fin 5) : finrank F (labelSpan (F := F) d.a (D \ cuts i)) = 6 := by
    have h := (hYRoots (e (i,0)).1 (e (i,0)).2).2.1
    rwa [he i] at h
  have hCutBC (i : Fin 5) : finrank F (labelSpan (F := F) d.b (D \ cuts i)) = 6 ∧
      finrank F (labelSpan (F := F) d.c (D \ cuts i)) = 6 := by
    obtain ⟨w,hw,hwN,hEq⟩ := hRootsP i
    have hi := (e (i,0)).2
    have hiCut : (e (i,0)).1 ∈ cuts i := Finset.mem_insert_self _ _
    have hn : activeLabels d w ≠ D := by
      intro h
      rw [h,Finset.sdiff_self] at hEq
      exact Finset.notMem_empty _ (hEq.symm ▸ hiCut)
    have hAct : activeLabels d w ⊆ D := fun k hk =>
      hSupport ▸ (mem_subspaceSupport _ _ _).mpr ⟨w,hw,(mem_activeLabels _ _ _).mp hk⟩
    have h := (hPRootRank w hw hwN (hCover ▸ hn)).2
    rwa [← hEq,Finset.sdiff_sdiff_eq_self hAct]
  have hRankA : finrank F (labelSpan (F := F) d.a D) = 7 := by
    have hAK : x ∈ labelKernel d.a D := (mem_labelKernel _ _ _).mpr (fun i hi => by
      by_contra hn
      have he := hCover ▸ hi
      exact (Finset.mem_sdiff.mp he).2 ((mem_activeLabels _ _ _).mpr hn))
    have hDim := labelKernel_finrank d.a D
    have hPos : 0 < finrank F (labelKernel d.a D) :=
      (Module.finrank_pos_iff_exists_ne_zero (R := F)).mpr ⟨⟨x,hAK⟩,fun h => hxN (congrArg Subtype.val h)⟩
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
    obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < B.card by omega)
    have hiP := (Finset.mem_filter.mp hi).2.1
    have hjQ := (Finset.mem_filter.mp hj).2.1
    have hiQ : dot (d.a i) q ≠ 0 := by
      rcases hNoZero i (Finset.mem_sdiff.mp (Finset.mem_filter.mp hi).1).2 with h | h | h
      · exact (h hiP).elim
      · exact h
      · exact (h (Finset.mem_filter.mp hi).2.2).elim
    have hjP : dot (d.a j) p ≠ 0 := by
      rcases hNoZero j (Finset.mem_sdiff.mp (Finset.mem_filter.mp hj).1).2 with h | h | h
      · exact h
      · exact (h hjQ).elim
      · exact (h (Finset.mem_filter.mp hj).2.2).elim
    have hl := two_separated_labels_raise_rank_by_two d.a E i j
      (fun h => Finset.disjoint_left.mp hEA h hi) (fun h => Finset.disjoint_left.mp hEB h hj)
      (fun h => Finset.disjoint_left.mp hDis hi (h.symm ▸ hj))
      q p (fun k hk => ⟨(hEZero k hk).2.1,(hEZero k hk).1⟩) hiQ hiP hjQ hjP
    have hSub : E ∪ {i,j} ⊆ D := by
      intro k hk
      rcases Finset.mem_union.mp hk with hk | hk
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hk)
      · rcases Finset.mem_insert.mp hk with rfl | hk
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hi)
        · obtain rfl := Finset.mem_singleton.mp hk
          exact Finset.mem_union_right _ hj
    have hLe := Submodule.finrank_mono (labelSpan_mono (F := F) d.a hSub)
    rw [hl,hE.2.1] at hLe
    omega
  have hEraseA := every_single_erasure_preserves_rank_of_paired_chart D e hD d.a hRankA hCutA hA.five
  have hPD (i : Fin 18) (w : Vec 8 F) : zornPolar (dt.a i) w = dot (d.a i) w := by
    change zornPolar (polarDualCoordinates (d.a i)) w = _
    rw [zornPolar_eq_dot_polarDual,polarDualCoordinates_involutive]
  have hYD (i : Fin 18) (w : Vec 8 F) : zornPolar (dt.b i) w = dot (d.b i) w := by
    change zornPolar (polarDualCoordinates (d.b i)) w = _
    rw [zornPolar_eq_dot_polarDual,polarDualCoordinates_involutive]
  have hZD (i : Fin 18) (w : Vec 8 F) : zornPolar (dt.c i) w = dot (d.c i) (pd w) := by
    change zornPolar (d.c i) w = dot (d.c i) (polarDualCoordinates w)
    rw [zornPolar_symm,zornPolar_eq_dot_polarDual]
    simp only [dot,mul_comm]
  have hDRank (v : Fin 18 → Vec 8 F) (U : Finset (Fin 18)) :
      finrank F (labelSpan (F := F) (fun i => pd (v i)) U) = finrank F (labelSpan (F := F) v U) :=
    finrank_labelSpan_unchanged_of_injective v U pd.toLinearMap pd.injective
  have hRootPA (i : Fin 5) : ∃ w : P, w ≠ 0 ∧ ∀ j : Fin 5, ∀ k : Fin 2,
      zornPolar (dt.a (e (j,k)).1) w.1 = 0 ↔ j = i := by
    obtain ⟨w,hw,hwN,hEq⟩ := hRootsP i
    refine ⟨⟨w,hw⟩,fun hn => hwN (congrArg Subtype.val hn),fun j k => ?_⟩
    rw [hPD,← not_ne_iff,← mem_activeLabels]
    have hh := chart_pair_membership D e i j k
    change (e (j,k)).1 ∈ cuts i ↔ j = i at hh
    rw [← hEq] at hh
    simpa only [Finset.mem_sdiff,(e (j,k)).2,true_and] using hh
  have hRootYB (i : Fin 5) : ∃ w : Y, w ≠ 0 ∧ ∀ j : Fin 5, ∀ k : Fin 2,
      zornPolar (dt.b (e (j,k)).1) w.1 = 0 ↔ j = i := by
    obtain ⟨w,hw,hwN,hEq⟩ := hRootsY i
    refine ⟨⟨w,hw⟩,fun hn => hwN (congrArg Subtype.val hn),fun j k => ?_⟩
    rw [hYD,← not_ne_iff,← mem_activeVectorLabels,hEq]
    simpa only [Finset.mem_sdiff,(e (j,k)).2,true_and,not_not] using chart_pair_membership D e i j k
  have hRootZC (i : Fin 5) : ∃ w : Z, w ≠ 0 ∧ ∀ j : Fin 5, ∀ k : Fin 2,
      zornPolar (dt.c (e (j,k)).1) w.1 = 0 ↔ j = i := by
    obtain ⟨w,hw,hwN,hEq⟩ := hRootsZ i
    refine ⟨⟨pd w,⟨w,hw,rfl⟩⟩,fun hn => hwN (pd.injective ((congrArg Subtype.val hn).trans (pd.map_zero).symm)),fun j k => ?_⟩
    rw [hZD,show pd (pd w) = w from polarDualCoordinates_involutive w,← not_ne_iff,← mem_activeVectorLabels,hEq]
    simpa only [Finset.mem_sdiff,(e (j,k)).2,true_and,not_not] using chart_pair_membership D e i j k
  obtain ⟨hSY,hSZ⟩ := zorn_null_eight_label_exact_ranks d x hxN hx0 hS
  rw [inputRows_rank] at hSY
  rw [outputColumns_rank] at hSZ
  change finrank F (labelSpan (F := F) d.b S) = 6 at hSY
  change finrank F (labelSpan (F := F) d.c S) = 6 at hSZ
  have hY : finrank F Y = 2 := by
    have h := labelKernel_finrank d.b S
    change finrank F Y + _ = 8 at h
    omega
  have hZ : finrank F Z = 2 := by
    rw [pd.finrank_map_eq]
    have h := labelKernel_finrank d.c S
    change finrank F Zc + _ = 8 at h
    omega
  have hYN : TotallySingular Y := fun w hw => active_second_kernel_totallySingular d hxN w hw
  have hZN : TotallySingular Z := by
    rintro _ ⟨w,hw,rfl⟩
    change zornNorm (polarDualCoordinates w) = 0
    rw [zornNorm_polarDualCoordinates]
    exact active_output_kernel_totallySingular d hxN w hw
  have hAFull : finrank F (labelSpan (F := F) dt.a D) = 7 := (hDRank d.a D).trans hRankA
  have hBFull : finrank F (labelSpan (F := F) dt.b D) = 7 := (hDRank d.b D).trans hRankB
  obtain ⟨af,sa,haN,ha0,ha⟩ := normalized_frame_from_label_chart P hP D e dt.a hAFull
    (fun i hi => (hDRank d.a _).trans (hEraseA i hi)) (fun i => (hDRank d.a _).trans (hCutA i))
    (fun U hU => (hDRank d.a U).trans (hA.five U hU)) hRootPA
  obtain ⟨bf,sb,hbN,hb0,hb⟩ := normalized_frame_from_label_chart Y hY D e dt.b hBFull
    (fun i hi => (hDRank d.b _).trans (hEar i hi).1) (fun i => (hDRank d.b _).trans (hCutBC i).1)
    (fun U hU => (hDRank d.b U).trans (hB.five U hU)) hRootYB
  obtain ⟨cf,sc,hcN,hc0,hc⟩ := normalized_frame_from_label_chart Z hZ D e dt.c hRankC
    (fun i hi => (hEar i hi).2) (fun i => (hCutBC i).2) hC.five hRootZC
  obtain ⟨_,_,_,y₀,z₀c,hyN,hzN,hyNorm,hzNorm,hyS,hzS,_,_,_⟩ :=
    zorn_eight_label_common_support_inputs d hA hB hC x hxN hx0 hS (hCover ▸ hRankB) (hCover ▸ hRankC)
  let z₀ := pd z₀c
  have hz₀N : z₀ ≠ 0 := fun h => hzN (pd.injective (h.trans pd.map_zero.symm))
  have hz₀Norm : zornNorm z₀ = 0 := (zornNorm_polarDualCoordinates z₀c).trans hzNorm
  have hPZero (w : P) (i : Fin 18) (hi : i ∈ S) : zornPolar (dt.a i) w.1 = 0 :=
    (hPD i w.1).trans ((mem_labelKernel _ _ _).mp w.2 i hi)
  have hYZero (w : Y) (i : Fin 18) (hi : i ∈ S) : zornPolar (dt.b i) w.1 = 0 :=
    (hYD i w.1).trans ((mem_labelKernel _ _ _).mp w.2 i hi)
  have hZZero (w : Z) (i : Fin 18) (hi : i ∈ S) : zornPolar (dt.c i) w.1 = 0 := by
    have hw := w.2
    obtain ⟨t,ht,htw⟩ := hw
    rw [hZD,← htw]
    change dot (d.c i) (pd (pd t)) = 0
    rw [show pd (pd t) = t from polarDualCoordinates_involutive t]
    exact (mem_labelKernel _ _ _).mp ht i hi
  have hxZero (i : Fin 18) (hi : i ∉ S) : zornPolar (dt.a i) x = 0 := by
    change i ∉ activeLabels d x at hi
    simpa only [hPD,mem_activeLabels,not_not] using hi
  have hyZero (i : Fin 18) (hi : i ∉ S) : zornPolar (dt.b i) y₀ = 0 := by
    change i ∉ activeLabels d x at hi
    rw [← hyS,mem_activeVectorLabels,not_not] at hi
    exact (hYD i y₀).trans hi
  have hzZero (i : Fin 18) (hi : i ∉ S) : zornPolar (dt.c i) z₀ = 0 := by
    change i ∉ activeLabels d x at hi
    rw [← hzS,mem_activeVectorLabels,not_not] at hi
    rw [hZD,show pd z₀ = z₀c from polarDualCoordinates_involutive z₀c]
    exact hi
  obtain ⟨u,hu⟩ := exists_polar_eq_one hxN
  obtain ⟨v,hv⟩ := exists_polar_eq_one hyN
  obtain ⟨w,hw⟩ := exists_polar_eq_one hz₀N
  let qa (y : Y) (z : Z) := zornPolar (zorn u y.1) z.1
  let qb (x : P) (z : Z) := zornPolar (zorn x.1 v) z.1
  let qc (x : P) (y : Y) := zornPolar (zorn x.1 y.1) w
  have hFacA (y : Y) (z : Z) (t : Vec 8 F) : zornPolar (zorn t y.1) z.1 = qa y z * zornPolar x t := by
    rw [mul_comm]
    apply zorn_null_first_orthogonal_contraction x u y.1 z.1 hxN hx0 hu
    · intro t
      exact zorn_trilinear_zero_of_termwise_vanishing dt _ _ _ (fun i => by
        by_cases hi : i ∈ S
        · exact Or.inr (Or.inl (hYZero y i hi))
        · exact Or.inl (hxZero i hi))
    · intro t
      exact zorn_trilinear_zero_of_termwise_vanishing dt _ _ _ (fun i => by
        by_cases hi : i ∈ S
        · exact Or.inr (Or.inr (hZZero z i hi))
        · exact Or.inl (hxZero i hi))
  have hFacB (a : P) (z : Z) (t : Vec 8 F) : zornPolar (zorn a.1 t) z.1 = qb a z * zornPolar y₀ t := by
    rw [mul_comm]
    apply zorn_null_second_orthogonal_contraction y₀ v a.1 z.1 hyN hyNorm hv
    · intro t
      exact zorn_trilinear_zero_of_termwise_vanishing dt _ _ _ (fun i => by
        by_cases hi : i ∈ S
        · exact Or.inl (hPZero a i hi)
        · exact Or.inr (Or.inl (hyZero i hi)))
    · intro t
      exact zorn_trilinear_zero_of_termwise_vanishing dt _ _ _ (fun i => by
        by_cases hi : i ∈ S
        · exact Or.inr (Or.inr (hZZero z i hi))
        · exact Or.inr (Or.inl (hyZero i hi)))
  have hFacC (a : P) (b : Y) (t : Vec 8 F) : zornPolar (zorn a.1 b.1) t = qc a b * zornPolar z₀ t := by
    rw [mul_comm]
    apply zorn_null_third_orthogonal_contraction z₀ w a.1 b.1 hz₀N hz₀Norm hw
    · intro t
      exact zorn_trilinear_zero_of_termwise_vanishing dt _ _ _ (fun i => by
        by_cases hi : i ∈ S
        · exact Or.inl (hPZero a i hi)
        · exact Or.inr (Or.inr (hzZero i hi)))
    · intro t
      exact zorn_trilinear_zero_of_termwise_vanishing dt _ _ _ (fun i => by
        by_cases hi : i ∈ S
        · exact Or.inr (Or.inl (hYZero b i hi))
        · exact Or.inr (Or.inr (hzZero i hi)))
  have hyOut : y₀ ∉ Y := by
    intro hn
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    exact (mem_activeVectorLabels _ _ _).mp (hyS.symm ▸ hi) ((mem_labelKernel _ _ _).mp hn i hi)
  have hNonzero : ∃ y z, qa y z ≠ 0 := by
    obtain ⟨t,y,hy,z,hz,h⟩ := zorn_null_third_pencil_detects_second_input_outside Y Z hY hZ hZN y₀ hyOut
      (fun t z hz => zorn_trilinear_zero_of_termwise_vanishing dt _ _ _ (fun i => by
        by_cases hi : i ∈ S
        · exact Or.inr (Or.inr (hZZero ⟨z,hz⟩ i hi))
        · exact Or.inr (Or.inl (hyZero i hi))))
    refine ⟨⟨y,hy⟩,⟨z,hz⟩,fun hq => h ?_⟩
    rw [hFacA ⟨y,hy⟩ ⟨z,hz⟩ t,hq,zero_mul]
  have hDiagGen (r y z : Vec 8 F) (G : Finset (Fin 18)) (hr : r ≠ 0) (hInd : ∀ s : F, x ≠ s • r)
      (hr0 : zornNorm r = 0) (hrx : zornPolar r x = 0)
      (hKill : ∀ i ∈ G, dot (d.a i) r = 0 ∧ dot (d.a i) x = 0)
      (hyG : activeVectorLabels d.b y = G) (hzG : activeVectorLabels d.c z = G)
      (hy : y ∈ Y) (hz : z ∈ Zc) (j : Fin 5) (hj : (e (j,0)).1 ∈ G) :
      ∃ y' z', bf.evaluate j y' * cf.evaluate j z' ≠ 0 ∧ qa y' z' = 0 := by
    let y' : Y := ⟨y,hy⟩
    let z' : Z := ⟨pd z,⟨z,hz,rfl⟩⟩
    have hCon := group_generator_zero_contraction d r x y z hr hInd hr0 hx0 hrx G
      (Finset.disjoint_left.mpr (fun i hi h => (mem_activeLabels _ _ _).mp h (hKill i hi).1))
      (Finset.disjoint_left.mpr (fun i hi h => (mem_activeLabels _ _ _).mp h (hKill i hi).2))
      hyG.le hzG.le u
    refine ⟨y',z',mul_ne_zero ?_ ?_,hCon⟩
    · change zornPolar (bf.columns (j,0)) y ≠ 0
      rw [hb,hb0,one_smul,hYD]
      exact (mem_activeVectorLabels _ _ _).mp (hyG.symm ▸ hj)
    · change zornPolar (cf.columns (j,0)) (pd z) ≠ 0
      rw [hc,hc0,one_smul,hZD,show pd (pd z) = z from polarDualCoordinates_involutive z]
      exact (mem_activeVectorLabels _ _ _).mp (hzG.symm ▸ hj)
  have hDiag (i : Fin 5) : ∃ y z, bf.evaluate i y * cf.evaluate i z ≠ 0 ∧ qa y z = 0 := by
    rcases Finset.mem_union.mp (e (i,0)).2 with h | h
    · apply hDiagGen p y₁ z₁ (E ∪ A) (fun he => by simp [he,zornPolar] at hpq) _ hp0 hpx _ hy₁S hz₁S hy₁ hz₁ i h
      · intro s he
        have hf := hqx
        rw [he,zornPolar_smul_right,zornPolar_symm q p,hpq,mul_one] at hf
        exact hxN (by rw [he,hf,zero_smul])
      · intro k hk
        rcases Finset.mem_union.mp hk with he | ha
        · exact ⟨(hEZero k he).1,(hEZero k he).2.2⟩
        · exact (Finset.mem_filter.mp ha).2
    · apply hDiagGen q y₂ z₂ (E ∪ B) (fun he => by simp [he,zornPolar] at hpq) _ hq0 hqx _ hy₂S hz₂S hy₂ hz₂ i
        (Finset.mem_union_right _ h)
      · intro s he
        have hf := hpx
        rw [he,zornPolar_smul_right,hpq,mul_one] at hf
        exact hxN (by rw [he,hf,zero_smul])
      · intro k hk
        rcases Finset.mem_union.mp hk with he | ha
        · exact ⟨(hEZero k he).2.1,(hEZero k he).2.2⟩
        · exact (Finset.mem_filter.mp ha).2
  refine zorn_normalized_pair_contraction_impossible P Y Z hP hY hPN hYN hZN af bf cf
    (fun i => (sa (i,1) * sb (i,1) * sc (i,1))⁻¹) x y₀ z₀ hxN
    (LinearMap.ext (fun a : P => hPX a.1 a.2)) qa qb qc hFacA hFacB hFacC hNonzero hDiag ?_
  intro a b c h
  apply zorn_normalized_pair_expansion dt D e af.columns bf.columns cf.columns sa sb sc ha hb hc ha0 hb0 hc0 haN hbN hcN
  intro i hi
  have hiS : i ∈ S := by
    by_contra hn
    exact hi (hCover.symm ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hn⟩)
  rcases h with haP | hbY | hcZ
  · rw [hPZero ⟨a,haP⟩ i hiS,zero_mul,zero_mul]
  · rw [hYZero ⟨b,hbY⟩ i hiS,mul_zero,zero_mul]
  · rw [hZZero ⟨c,hcZ⟩ i hiS,mul_zero]

end OctonionRank
