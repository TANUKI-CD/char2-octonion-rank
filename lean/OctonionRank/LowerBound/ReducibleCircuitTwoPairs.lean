import OctonionRank.LowerBound.ReducibleCircuitRemaining

namespace OctonionRank

open Module

variable {F : Type*} [Field F] [CharP F 2] [IsAlgClosed F]

theorem zorn_eight_null_complement_output_rank_ge_seven
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (hA : ZornFiveIndependentNoSingularSix d.a) (hB : ZornFiveIndependentNoSingularSix d.b)
    (hC : ZornFiveIndependentNoSingularSix d.c)
    (x : Vec 8 F) (hx : x ≠ 0) (hx0 : zornNorm x = 0) (hxA : (activeLabels d x).card = 8) :
    7 ≤ finrank F (labelSpan (F := F) d.c (Finset.univ \ activeLabels d x)) := by
  classical
  let S := activeLabels d x
  let D := Finset.univ \ S
  let V := labelKernel d.c D
  have hD : D.card = 10 := by
    change (Finset.univ \ S).card = 10
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S),Finset.card_univ,Fintype.card_fin,hxA]
  have hLow := (zorn_opposing_eight_label_ranks d D (by omega)).2
  by_contra! hn
  change finrank F (labelSpan (F := F) d.c D) < 7 at hn
  have hVdim := labelKernel_finrank d.c D
  have hV₂ : finrank F V = 2 := by
    change finrank F V + finrank F (labelSpan (F := F) d.c D) = 8 at hVdim
    omega
  have hSecond := (zorn_null_eight_label_exact_ranks d x hx hx0 hxA).1
  rw [inputRows_rank] at hSecond
  have hSing : TotallySingular V := complementary_output_kernel_totallySingular d S (by exact hSecond.trans_lt (by decide))
  obtain ⟨hNoA,hNoB,hNoC⟩ := zorn_exclude_null_activities_all_modes d hA hB hC
  have hNine := zorn_output_null_pencil_support_ge_nine d V hV₂ hSing hNoA
    (fun y hy hy0 => ⟨(hNoB y hy hy0).1,(hNoB y hy hy0).2.1⟩) hNoC
  have hSupport := subspaceSupport_labelKernel_subset d.c D
  have hComp : Finset.univ \ D = S := by
    ext i
    simp [D]
  rw [hComp] at hSupport
  have hCount := Finset.card_le_card hSupport
  change (subspaceSupport d.c V).card ≤ S.card at hCount
  change S.card = 8 at hxA
  omega

theorem zorn_two_pair_second_roots_are_double
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (hA : ZornFiveIndependentNoSingularSix d.a) (hB : ZornFiveIndependentNoSingularSix d.b)
    (hC : ZornFiveIndependentNoSingularSix d.c)
    (x : Vec 8 F) (hx : x ≠ 0) (hx0 : zornNorm x = 0) (hxA : (activeLabels d x).card = 8)
    (E A B : Finset (Fin 18)) (hE : E.card = 6) (hAs : A.card = 2) (hBs : B.card = 2)
    (hEA : Disjoint E A) (hEB : Disjoint E B) (hAB : Disjoint A B)
    (hCover : (E ∪ A) ∪ B = Finset.univ \ activeLabels d x)
    (p q : Vec 8 F) (hEzero : ∀ i ∈ E, dot (d.a i) p = 0 ∧ dot (d.a i) q = 0)
    (hAeval : ∀ i ∈ A, dot (d.a i) p ≠ 0 ∧ dot (d.a i) q = 0)
    (hBeval : ∀ i ∈ B, dot (d.a i) p = 0 ∧ dot (d.a i) q ≠ 0)
    (y z : Vec 8 F) (hy : y ∈ labelKernel d.b (activeLabels d x)) (hz : z ∈ labelKernel d.b (activeLabels d x))
    (hyS : activeVectorLabels d.b y = E ∪ A) (hzS : activeVectorLabels d.b z = E ∪ B) [DecidableEq F] :
    let D := (E ∪ A) ∪ B
    let root (i : Fin 18) := dot (d.b i) y / dot (d.b i) z
    finrank F (labelSpan (F := F) d.c D) = 7 ∧
      ∀ t ∈ E.image root, (E.filter (fun i => root i = t)).card = 2 := by
  classical
  dsimp only
  let D := (E ∪ A) ∪ B
  let Y := labelKernel d.b (activeLabels d x)
  obtain ⟨_,hNoB,hNoC⟩ := zorn_exclude_null_activities_all_modes d hA hB hC
  have hAct (v : Vec 8 F) (hv : v ∈ Y) (hvN : v ≠ 0) :
      let S := activeVectorLabels d.b v
      8 ≤ S.card ∧ (S.card = 8 → finrank F (labelSpan (F := F) d.c S) ≤ 6) ∧
        (S.card = 9 → finrank F (labelSpan (F := F) d.a S) + finrank F (labelSpan (F := F) d.c S) ≤ 13) := by
    dsimp only
    have hv0 := active_second_kernel_totallySingular d hx v hv
    refine ⟨zorn_second_kernel_min_activity d hx hx0 hxA hNoB
      (fun z hz hz0 => ⟨(hNoC z hz hz0).1,(hNoC z hz hz0).2.1⟩) hv hvN,
      fun h8 => (zorn_second_null_eight_label_exact_ranks d hvN hv0 h8).2.le,fun h9 => ?_⟩
    have h := zorn_second_null_active_rank_le d hvN hv0
    rw [h9] at h
    exact h
  have hD : D.card = 10 := by
    change ((E ∪ A) ∪ B).card = 10
    rw [hCover,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,hxA]
  have hRest : (D \ E).card = 4 := by
    have hED : E ⊆ D := fun _ h => Finset.mem_union_left _ (Finset.mem_union_left _ h)
    rw [Finset.card_sdiff_of_subset hED,hD,hE]
  have hLI := label_independent_of_five_wise d.c hC.five (D \ E) (by omega)
  have hRestRank := (linearIndependent_labelSpan_card d.c (D \ E)).mp hLI
  have hLow : 7 ≤ finrank F (labelSpan (F := F) d.c D) := by
    change 7 ≤ finrank F (labelSpan (F := F) d.c ((E ∪ A) ∪ B))
    rw [hCover]
    exact zorn_eight_null_complement_output_rank_ge_seven d hA hB hC x hx hx0 hxA
  exact two_pair_root_fibers d.a d.b d.c Y E A B hE hAs hBs hEA hEB hAB p q hEzero hAeval hBeval hA.five
    hAct y z hy hz hyS hzS hLow (by change 3 ≤ finrank F (labelSpan (F := F) d.c (D \ E)); omega)
    (fun S _ hc => (zorn_opposing_eight_label_ranks d S hc.ge).2)

omit [CharP F 2] [IsAlgClosed F] in
theorem zorn_opposing_swap_first_evaluation
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (x : Vec 8 F) (i : Fin 18) :
    dot (d.toZornTrilinear.swapSecondThird.toCoordinate.a i) (zornConjugate x) = dot (d.a i) x := by
  change dot (polarDualCoordinates (zornConjugate (polarDualCoordinates (d.a i)))) (zornConjugate x) = _
  rw [← zornPolar_eq_dot_polarDual,zornPolar_conjugate,← dot_polarDualCoordinates]

omit [CharP F 2] [IsAlgClosed F] in
theorem zorn_opposing_swap_output_evaluation
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (z : Vec 8 F) (i : Fin 18) :
    dot (d.toZornTrilinear.swapSecondThird.toCoordinate.b i) (polarDualCoordinates z) = dot (d.c i) z := by
  change dot (polarDualCoordinates (d.c i)) (polarDualCoordinates z) = _
  rw [← zornPolar_eq_dot_polarDual,zornPolar_polarDualCoordinates]

omit [CharP F 2] [IsAlgClosed F] in
theorem zorn_opposing_swap_preserves_circuit_conditions
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (hA : ZornFiveIndependentNoSingularSix d.a) (hB : ZornFiveIndependentNoSingularSix d.b)
    (hC : ZornFiveIndependentNoSingularSix d.c) :
    let D := d.toZornTrilinear.swapSecondThird.toCoordinate
    ZornFiveIndependentNoSingularSix D.a ∧ ZornFiveIndependentNoSingularSix D.b ∧
      ZornFiveIndependentNoSingularSix D.c := by
  let D := d.toZornTrilinear.swapSecondThird.toCoordinate
  let e := LinearEquiv.ofInvolutive (zornConjugateLinear (F := F)) zornConjugate_involutive
  let f := LinearEquiv.ofInvolutive (polarDualCoordinatesLinear (F := F)) polarDualCoordinates_involutive
  refine ⟨zorn_circuit_conditions_transport d.a D.a e ?_ zornNorm_conjugate hA,
    zorn_circuit_conditions_transport d.c D.b f ?_ zornNorm_polarDualCoordinates hC,
    zorn_circuit_conditions_transport d.b D.c f ?_ zornNorm_polarDualCoordinates hB⟩
  · intro x i
    change dot (d.a i) x = 0 ↔ dot (D.a i) (zornConjugate x) = 0
    rw [zorn_opposing_swap_first_evaluation]
  · intro z i
    change dot (d.c i) z = 0 ↔ dot (D.b i) (polarDualCoordinates z) = 0
    rw [zorn_opposing_swap_output_evaluation]
  · intro y i
    change dot (d.b i) y = 0 ↔ dot (polarDualCoordinates (d.b i)) (polarDualCoordinates y) = 0
    rw [← zornPolar_eq_dot_polarDual,zornPolar_polarDualCoordinates]

theorem zorn_two_pair_output_roots_are_double
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (hA : ZornFiveIndependentNoSingularSix d.a) (hB : ZornFiveIndependentNoSingularSix d.b)
    (hC : ZornFiveIndependentNoSingularSix d.c)
    (x : Vec 8 F) (hx : x ≠ 0) (hx0 : zornNorm x = 0) (hxA : (activeLabels d x).card = 8)
    (E A B : Finset (Fin 18)) (hE : E.card = 6) (hAs : A.card = 2) (hBs : B.card = 2)
    (hEA : Disjoint E A) (hEB : Disjoint E B) (hAB : Disjoint A B)
    (hCover : (E ∪ A) ∪ B = Finset.univ \ activeLabels d x)
    (p q : Vec 8 F) (hEzero : ∀ i ∈ E, dot (d.a i) p = 0 ∧ dot (d.a i) q = 0)
    (hAeval : ∀ i ∈ A, dot (d.a i) p ≠ 0 ∧ dot (d.a i) q = 0)
    (hBeval : ∀ i ∈ B, dot (d.a i) p = 0 ∧ dot (d.a i) q ≠ 0)
    (y z : Vec 8 F) (hy : y ∈ labelKernel d.c (activeLabels d x)) (hz : z ∈ labelKernel d.c (activeLabels d x))
    (hyS : activeVectorLabels d.c y = E ∪ A) (hzS : activeVectorLabels d.c z = E ∪ B) [DecidableEq F] :
    let D := (E ∪ A) ∪ B
    let root (i : Fin 18) := dot (d.c i) y / dot (d.c i) z
    finrank F (labelSpan (F := F) d.b D) = 7 ∧
      ∀ t ∈ E.image root, (E.filter (fun i => root i = t)).card = 2 := by
  classical
  dsimp only
  let D := d.toZornTrilinear.swapSecondThird.toCoordinate
  obtain ⟨hDA,hDB,hDC⟩ := zorn_opposing_swap_preserves_circuit_conditions d hA hB hC
  have hAct : activeLabels D (zornConjugate x) = activeLabels d x := (zorn_output_coordinate_supports d x y).1
  have hY : polarDualCoordinates y ∈ labelKernel D.b (activeLabels D (zornConjugate x)) := by
    rw [hAct]
    apply (mem_labelKernel _ _ _).mpr
    intro i hi
    rw [zorn_opposing_swap_output_evaluation]
    exact (mem_labelKernel _ _ _).mp hy i hi
  have hZ : polarDualCoordinates z ∈ labelKernel D.b (activeLabels D (zornConjugate x)) := by
    rw [hAct]
    apply (mem_labelKernel _ _ _).mpr
    intro i hi
    rw [zorn_opposing_swap_output_evaluation]
    exact (mem_labelKernel _ _ _).mp hz i hi
  have hE' : ∀ i ∈ E, dot (D.a i) (zornConjugate p) = 0 ∧ dot (D.a i) (zornConjugate q) = 0 := by
    intro i hi
    rw [zorn_opposing_swap_first_evaluation,zorn_opposing_swap_first_evaluation]
    exact hEzero i hi
  have hA' : ∀ i ∈ A, dot (D.a i) (zornConjugate p) ≠ 0 ∧ dot (D.a i) (zornConjugate q) = 0 := by
    intro i hi
    rw [zorn_opposing_swap_first_evaluation,zorn_opposing_swap_first_evaluation]
    exact hAeval i hi
  have hB' : ∀ i ∈ B, dot (D.a i) (zornConjugate p) = 0 ∧ dot (D.a i) (zornConjugate q) ≠ 0 := by
    intro i hi
    rw [zorn_opposing_swap_first_evaluation,zorn_opposing_swap_first_evaluation]
    exact hBeval i hi
  have h := zorn_two_pair_second_roots_are_double D hDA hDB hDC (zornConjugate x) (zornConjugate_ne_zero hx)
    (by rwa [zornNorm_conjugate]) (hAct.symm ▸ hxA) E A B hE hAs hBs hEA hEB hAB
    (hAct.symm ▸ hCover) (zornConjugate p) (zornConjugate q) hE' hA' hB'
    (polarDualCoordinates y) (polarDualCoordinates z) hY hZ
    (((zorn_output_coordinate_supports d x y).2).trans hyS) (((zorn_output_coordinate_supports d x z).2).trans hzS)
  have hRank : finrank F (labelSpan (F := F) D.c ((E ∪ A) ∪ B)) =
      finrank F (labelSpan (F := F) d.b ((E ∪ A) ∪ B)) :=
    finrank_labelSpan_unchanged_of_injective _ _ polarDualCoordinatesLinear
      (Function.LeftInverse.injective polarDualCoordinates_involutive)
  have hRatio (i : Fin 18) : dot (D.b i) (polarDualCoordinates y) / dot (D.b i) (polarDualCoordinates z) =
      dot (d.c i) y / dot (d.c i) z := by
    rw [zorn_opposing_swap_output_evaluation,zorn_opposing_swap_output_evaluation]
  dsimp only at h
  exact ⟨hRank.symm.trans h.1,by simpa only [hRatio] using h.2⟩

set_option maxHeartbeats 700000 in
theorem zorn_reducible_two_pair_root_data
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
    let L := Finset.univ \ E
    let A := L.filter fun i => dot (d.a i) p = 0 ∧ dot (d.a i) x = 0
    let B := L.filter fun i => dot (d.a i) q = 0 ∧ dot (d.a i) x = 0
    let D := (E ∪ A) ∪ B
    let S := activeLabels d x
    S.card = 8 ∧ D = Finset.univ \ S ∧ A.card = 2 ∧ B.card = 2 ∧
      finrank F (labelSpan (F := F) d.b D) = 7 ∧ finrank F (labelSpan (F := F) d.c D) = 7 ∧
      ∃ y₁ y₂ z₁ z₂ : Vec 8 F,
        y₁ ∈ labelKernel d.b S ∧ y₂ ∈ labelKernel d.b S ∧
        z₁ ∈ labelKernel d.c S ∧ z₂ ∈ labelKernel d.c S ∧
        activeVectorLabels d.b y₁ = E ∪ A ∧ activeVectorLabels d.b y₂ = E ∪ B ∧
        activeVectorLabels d.c z₁ = E ∪ A ∧ activeVectorLabels d.c z₂ = E ∪ B ∧
        (∀ t ∈ E.image (fun i => dot (d.b i) y₁ / dot (d.b i) y₂),
          (E.filter (fun i => dot (d.b i) y₁ / dot (d.b i) y₂ = t)).card = 2) ∧
        (∀ t ∈ E.image (fun i => dot (d.c i) z₁ / dot (d.c i) z₂),
          (E.filter (fun i => dot (d.c i) z₁ / dot (d.c i) z₂ = t)).card = 2) := by
  classical
  dsimp only
  let L := Finset.univ \ E
  let A := L.filter fun i => dot (d.a i) p = 0 ∧ dot (d.a i) x = 0
  let B := L.filter fun i => dot (d.a i) q = 0 ∧ dot (d.a i) x = 0
  let S := activeLabels d x
  have hpN : p ≠ 0 := fun h => by simp [h,zornPolar] at hpq
  have hqN : q ≠ 0 := fun h => by simp [h,zornPolar] at hpq
  have hSepP (s : F) : x ≠ s • p := by
    intro h
    rw [h,zornPolar_smul_right,zornPolar_symm q p,hpq,mul_one] at hqx
    exact hxN (by rw [h,hqx,zero_smul])
  have hSepQ (s : F) : x ≠ s • q := by
    intro h
    rw [h,zornPolar_smul_right,hpq,mul_one] at hpx
    exact hxN (by rw [h,hpx,zero_smul])
  have hpqN : zornNorm (p+q) ≠ 0 := by simp [zornNorm_add,hp0,hq0,hpq]
  obtain ⟨hEzero,hNotAll⟩ := zorn_six_circuit_reducible_frame_evaluations d E hE p q x hp hq hx hpqN hFrame
  obtain ⟨hSc,hAc,hBc⟩ := zorn_reducible_six_circuit_remaining_two_pairs d hA hB hC E hE p q x hp hq hx hxN
    hp0 hq0 hx0 hpq hpx hqx hFrame
  obtain ⟨hNoA,hNoB,hNoC⟩ := zorn_exclude_null_activities_all_modes d hA hB hC
  obtain ⟨hDis,hPart,_,_,_⟩ := zorn_reducible_radical_groups_partition d E hE p q x hp hq hx hxN
    hp0 hq0 hx0 hpq hpx hqx hFrame hNoA hNoB (fun v hv hv0 => ⟨(hNoC v hv hv0).1,(hNoC v hv hv0).2.1⟩)
  change A ∪ B = L \ S at hPart
  have hEA : Disjoint E A := Finset.disjoint_left.mpr (fun i hi h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 hi)
  have hEB : Disjoint E B := Finset.disjoint_left.mpr (fun i hi h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 hi)
  have hCover : (E ∪ A) ∪ B = Finset.univ \ S := by
    rw [Finset.union_assoc,hPart]
    ext i
    by_cases hi : i ∈ E
    · have hS : i ∉ S := fun h => (mem_activeLabels _ _ _).mp h (hEzero _ hi).2.2
      simp [hi,hS]
    · simp [hi,L]
  have hAeval (i : Fin 18) (hi : i ∈ A) : dot (d.a i) q ≠ 0 ∧ dot (d.a i) p = 0 := by
    obtain ⟨hiL,hiP,hiX⟩ := Finset.mem_filter.mp hi
    refine ⟨?_,hiP⟩
    rcases hNotAll i (Finset.mem_sdiff.mp hiL).2 with h | h | h
    · exact (h hiP).elim
    · exact h
    · exact (h hiX).elim
  have hBeval (i : Fin 18) (hi : i ∈ B) : dot (d.a i) q = 0 ∧ dot (d.a i) p ≠ 0 := by
    obtain ⟨hiL,hiQ,hiX⟩ := Finset.mem_filter.mp hi
    refine ⟨hiQ,?_⟩
    rcases hNotAll i (Finset.mem_sdiff.mp hiL).2 with h | h | h
    · exact h
    · exact (h hiQ).elim
    · exact (h hiX).elim
  obtain ⟨y₁,z₁,hy₁,hz₁,hy₁S,hz₁S⟩ := zorn_reducible_pair_supplies_full_opposing_supports d hA hB hC
    E hE.1 p q x hpN hSepP hp0 hq0 hx0 hpq hpx hEzero hNotAll hAc
  obtain ⟨y₂,z₂,hy₂,hz₂,hy₂S,hz₂S⟩ := zorn_reducible_pair_supplies_full_opposing_supports d hA hB hC
    E hE.1 q p x hqN hSepQ hq0 hp0 hx0 ((zornPolar_symm q p).trans hpq) hqx
    (fun i hi => ⟨(hEzero i hi).2.1,(hEzero i hi).1,(hEzero i hi).2.2⟩)
    (fun i hi => by rcases hNotAll i hi with h | h | h; exacts [Or.inr (Or.inl h),Or.inl h,Or.inr (Or.inr h)]) hBc
  obtain ⟨hCRank,hYRoot⟩ := zorn_two_pair_second_roots_are_double d hA hB hC x hxN hx0 hSc E A B hE.1 hAc hBc
    hEA hEB hDis hCover q p (fun i hi => ⟨(hEzero i hi).2.1,(hEzero i hi).1⟩) hAeval hBeval y₁ y₂ hy₁ hy₂ hy₁S hy₂S
  obtain ⟨hBRank,hZRoot⟩ := zorn_two_pair_output_roots_are_double d hA hB hC x hxN hx0 hSc E A B hE.1 hAc hBc
    hEA hEB hDis hCover q p (fun i hi => ⟨(hEzero i hi).2.1,(hEzero i hi).1⟩) hAeval hBeval z₁ z₂ hz₁ hz₂ hz₁S hz₂S
  exact ⟨hSc,hCover,hAc,hBc,hBRank,hCRank,y₁,y₂,z₁,z₂,hy₁,hy₂,hz₁,hz₂,hy₁S,hy₂S,hz₁S,hz₂S,hYRoot,hZRoot⟩

end OctonionRank
