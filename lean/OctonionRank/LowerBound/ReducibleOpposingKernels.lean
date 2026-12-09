import OctonionRank.LowerBound.ReducibleGroupGale
import OctonionRank.LowerBound.ThreeModeNullActivity

namespace OctonionRank

open Module

variable {F : Type*} [Field F] [CharP F 2] [IsAlgClosed F]

theorem zorn_second_null_pencil_support_ge_nine
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (hA : ZornFiveIndependentNoSingularSix d.a) (hB : ZornFiveIndependentNoSingularSix d.b)
    (hC : ZornFiveIndependentNoSingularSix d.c)
    (W : Submodule F (Vec 8 F)) (hW : finrank F W = 2) (hSing : TotallySingular W) :
    9 ≤ (subspaceSupport d.b W).card := by
  let D := d.toZornTrilinear.swapSecondThird.swapFirstSecond.toCoordinate
  let e := (zornOutputCycleInputEquiv (F := F)).symm
  let W' := W.map e.toLinearMap
  obtain ⟨hDA,hDB,hDC⟩ := zorn_output_cycle_preserves_circuit_conditions d hA hB hC
  obtain ⟨hNoA,hNoB,hNoC⟩ := zorn_exclude_null_activities_all_modes D hDA hDB hDC
  have hW' : finrank F W' = 2 := (e.finrank_map_eq W).trans hW
  have hSing' : TotallySingular W' := by
    rintro _ ⟨x,hx,rfl⟩
    exact (zorn_output_cycle_input_equiv_symm_norm x).trans (hSing x hx)
  have hEq : subspaceSupport D.c W' = subspaceSupport d.b W := by
    ext i
    rw [mem_subspaceSupport,mem_subspaceSupport]
    constructor
    · rintro ⟨_,⟨x,hx,rfl⟩,hi⟩
      refine ⟨x,hx,(mem_activeVectorLabels _ _ _).mp ?_⟩
      have h := (zorn_cycle_output_to_first_supports d 0 x 0).2.2
      rw [← h]
      exact (mem_activeVectorLabels _ _ _).mpr hi
    · rintro ⟨x,hx,hi⟩
      refine ⟨e x,⟨x,hx,rfl⟩,(mem_activeVectorLabels _ _ _).mp ?_⟩
      have h := (zorn_cycle_output_to_first_supports d 0 x 0).2.2
      change activeVectorLabels D.c (e x) = activeVectorLabels d.b x at h
      rw [h]
      exact (mem_activeVectorLabels _ _ _).mpr hi
  rw [← hEq]
  exact zorn_output_null_pencil_support_ge_nine D W' hW' hSing' hNoA
    (fun x hx hn => ⟨(hNoB x hx hn).1,(hNoB x hx hn).2.1⟩) hNoC

omit [CharP F 2] in
theorem zorn_reducible_group_opposing_kernels
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (E : Finset (Fin 18)) (hE : E.card = 6)
    (p q z : Vec 8 F) (hp : p ≠ 0) (hSep : ∀ s : F, z ≠ s • p)
    (hp0 : zornNorm p = 0) (hq0 : zornNorm q = 0) (hz0 : zornNorm z = 0)
    (hpq : zornPolar p q = 1) (hpz : zornPolar p z = 0)
    (hEz : ∀ i ∈ E, dot (d.a i) p = 0 ∧ dot (d.a i) q = 0 ∧ dot (d.a i) z = 0)
    (hNoZero : ∀ i ∉ E, dot (d.a i) p ≠ 0 ∨ dot (d.a i) q ≠ 0 ∨ dot (d.a i) z ≠ 0)
    [DecidableEq F] :
    let L := Finset.univ \ E
    let A := L.filter fun i => dot (d.a i) p = 0 ∧ dot (d.a i) z = 0
    let K := L \ A
    let Y := labelKernel d.b K
    let Z := labelKernel d.c K
    finrank F Y + finrank F Z = A.card ∧
      TotallySingular Y ∧ TotallySingular Z ∧
      subspaceSupport d.b Y ⊆ E ∪ A ∧ subspaceSupport d.c Z ⊆ E ∪ A := by
  classical
  dsimp only
  let L := Finset.univ \ E
  let A := L.filter fun i => dot (d.a i) p = 0 ∧ dot (d.a i) z = 0
  let K := L \ A
  let Y := labelKernel d.b K
  let Z := labelKernel d.c K
  let U := (zornTangentColumns p z).mulVecLin.range
  have hS : subspaceSupport d.a U = K := by
    ext i
    constructor
    · intro hi
      have hL : i ∈ L := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun h =>
        label_not_in_two_column_support d.a p z i (hEz i h).1 (hEz i h).2.2 hi⟩
      exact Finset.mem_sdiff.mpr ⟨hL,fun h =>
        label_not_in_two_column_support d.a p z i (Finset.mem_filter.mp h).2.1
          (Finset.mem_filter.mp h).2.2 hi⟩
    · intro hi
      obtain ⟨hiL,hiA⟩ := Finset.mem_sdiff.mp hi
      have hEnds : dot (d.a i) p ≠ 0 ∨ dot (d.a i) z ≠ 0 := by
        by_contra! h
        exact hiA (Finset.mem_filter.mpr ⟨hiL,h⟩)
      have hCols (a b : F) : (zornTangentColumns p z).mulVec ![a,b] = a • p + b • z := by
        rw [nullPlaneColumns_mulVec]
        rfl
      apply (mem_subspaceSupport _ _ _).mpr
      rcases hEnds with h | h
      · exact ⟨p,⟨![1,0],by simpa using hCols 1 0⟩,h⟩
      · exact ⟨z,⟨![0,1],by simpa using hCols 0 1⟩,h⟩
  have hLcard : L.card = 12 := by
    change (Finset.univ \ E).card = _
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ E),Finset.card_univ,Fintype.card_fin,hE]
  have hw0 : zornNorm (p+q) ≠ 0 := by rw [zornNorm_add,hp0,hq0,hpq,zero_add,zero_add]; exact one_ne_zero
  have hW : activeLabels d (p+q) ⊆ L := by
    intro i hi
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun h => (mem_activeLabels _ _ _).mp hi ?_⟩
    change dotLinear (d.a i) (p+q) = 0
    rw [map_add]
    change dot (d.a i) p + dot (d.a i) q = 0
    rw [(hEz i h).1,(hEz i h).2.1,zero_add]
  have hQ : activeLabels d q ⊆ L := fun i hi =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun h => (mem_activeLabels _ _ _).mp hi (hEz i h).2.1⟩
  have hw (i : Fin 18) (hi : i ∈ A) : dot (d.a i) q ≠ 0 := by
    obtain ⟨hiL,hiP,hiZ⟩ := Finset.mem_filter.mp hi
    rcases hNoZero i (Finset.mem_sdiff.mp hiL).2 with h | h | h
    · exact (h hiP).elim
    · exact h
    · exact (h hiZ).elim
  have hRank := zorn_null_pencil_erasure_rank_loss_sum d p z q (p+q) hp hSep hp0 hz0 hpz hw0
    L A hLcard (Finset.filter_subset _ _) hW hQ hw hS
  have hpU : p ∈ U := by
    refine ⟨![1,0],?_⟩
    change (zornTangentColumns p z).mulVec ![1,0] = p
    rw [nullPlaneColumns_mulVec]
    simp
  have hP : activeLabels d p ⊆ K := by
    intro i hi
    exact hS ▸ (mem_subspaceSupport _ _ _).mpr ⟨p,hpU,(mem_activeLabels _ _ _).mp hi⟩
  have hY : TotallySingular Y := fun y hy =>
    active_second_kernel_totallySingular d hp y ((mem_labelKernel _ _ _).mpr
      (fun i hi => (mem_labelKernel _ _ _).mp hy i (hP hi)))
  have hZ : TotallySingular Z := fun y hy =>
    active_output_kernel_totallySingular d hp y ((mem_labelKernel _ _ _).mpr
      (fun i hi => (mem_labelKernel _ _ _).mp hy i (hP hi)))
  have hComp : Finset.univ \ K = E ∪ A := by
    ext i
    by_cases hi : i ∈ E <;> by_cases hj : i ∈ A <;> simp [K,L,hi,hj]
  refine ⟨hRank,hY,hZ,?_,?_⟩
  · rw [← hComp]
    exact subspaceSupport_labelKernel_subset d.b K
  · rw [← hComp]
    exact subspaceSupport_labelKernel_subset d.c K

theorem zorn_two_term_group_opposing_dimensions
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (hA : ZornFiveIndependentNoSingularSix d.a) (hB : ZornFiveIndependentNoSingularSix d.b)
    (hC : ZornFiveIndependentNoSingularSix d.c)
    (Y Z : Submodule F (Vec 8 F)) (E A : Finset (Fin 18))
    (hE : E.card = 6) (hGroup : A.card = 2) (hDim : finrank F Y + finrank F Z = 2)
    (hY : TotallySingular Y) (hZ : TotallySingular Z)
    (hSuppY : subspaceSupport d.b Y ⊆ E ∪ A) (hSuppZ : subspaceSupport d.c Z ⊆ E ∪ A) :
    finrank F Y = 1 ∧ finrank F Z = 1 := by
  have hUnion : (E ∪ A).card ≤ 8 := by
    simpa only [hE,hGroup] using Finset.card_union_le E A
  have hNoY : finrank F Y ≠ 2 := fun h => by
    have hNine := zorn_second_null_pencil_support_ge_nine d hA hB hC Y h hY
    have hEight := (Finset.card_le_card hSuppY).trans hUnion
    omega
  have hNoZ : finrank F Z ≠ 2 := fun h => by
    obtain ⟨hNoA,hNoB,hNoC⟩ := zorn_exclude_null_activities_all_modes d hA hB hC
    have hNine := zorn_output_null_pencil_support_ge_nine d Z h hZ hNoA
      (fun x hx hn => ⟨(hNoB x hx hn).1,(hNoB x hx hn).2.1⟩) hNoC
    have hEight := (Finset.card_le_card hSuppZ).trans hUnion
    omega
  omega

end OctonionRank
