import OctonionRank.LowerBound.RadicalRootSlice

namespace OctonionRank

open Module

variable {F : Type*} [Field F] [CharP F 2] [IsAlgClosed F]

set_option maxHeartbeats 700000 in
theorem zorn_reducible_three_exceptional_split_impossible
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (hA : ZornFiveIndependentNoSingularSix d.a) (hB : ZornFiveIndependentNoSingularSix d.b)
    (hC : ZornFiveIndependentNoSingularSix d.c)
    (E : Finset (Fin 18)) (hE : E.card = 6) (p q x : Vec 8 F)
    (hp : p ≠ 0) (hq : q ≠ 0) (hx : x ≠ 0) (hSepP : ∀ s : F, x ≠ s • p) (hSepQ : ∀ s : F, x ≠ s • q)
    (hp0 : zornNorm p = 0) (hq0 : zornNorm q = 0) (hx0 : zornNorm x = 0)
    (hpq : zornPolar p q = 1) (hpx : zornPolar p x = 0) (hqx : zornPolar q x = 0)
    (hEz : ∀ i ∈ E, dot (d.a i) p = 0 ∧ dot (d.a i) q = 0 ∧ dot (d.a i) x = 0)
    (hNoZero : ∀ i ∉ E, dot (d.a i) p ≠ 0 ∨ dot (d.a i) q ≠ 0 ∨ dot (d.a i) x ≠ 0)
    [DecidableEq F]
    (hSingle : ((Finset.univ \ E).filter fun i => dot (d.a i) p = 0 ∧ dot (d.a i) x = 0).card = 1)
    (hDouble : ((Finset.univ \ E).filter fun i => dot (d.a i) q = 0 ∧ dot (d.a i) x = 0).card = 2) : False := by
  classical
  let L := Finset.univ \ E
  let A := L.filter fun i => dot (d.a i) p = 0 ∧ dot (d.a i) x = 0
  let B := L.filter fun i => dot (d.a i) q = 0 ∧ dot (d.a i) x = 0
  let Y := labelKernel d.b (activeLabels d x)
  let Z := labelKernel d.c (activeLabels d x)
  change A.card = 1 at hSingle
  change B.card = 2 at hDouble
  have hEA : Disjoint E A := by
    apply Finset.disjoint_left.mpr
    intro i hi h
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 hi
  have hEB : Disjoint E B := by
    apply Finset.disjoint_left.mpr
    intro i hi h
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 hi
  have hAeval (i : Fin 18) (hi : i ∈ A) : dot (d.a i) q ≠ 0 ∧ dot (d.a i) p = 0 := by
    obtain ⟨hiL,hiP,hiX⟩ := Finset.mem_filter.mp hi
    refine ⟨?_,hiP⟩
    rcases hNoZero i (Finset.mem_sdiff.mp hiL).2 with h | h | h
    · exact (h hiP).elim
    · exact h
    · exact (h hiX).elim
  have hBeval (i : Fin 18) (hi : i ∈ B) : dot (d.a i) q = 0 ∧ dot (d.a i) p ≠ 0 := by
    obtain ⟨hiL,hiQ,hiX⟩ := Finset.mem_filter.mp hi
    refine ⟨hiQ,?_⟩
    rcases hNoZero i (Finset.mem_sdiff.mp hiL).2 with h | h | h
    · exact h
    · exact (h hiQ).elim
    · exact (h hiX).elim
  have hAB : Disjoint A B := Finset.disjoint_left.mpr (fun i ha hb => (hAeval i ha).1 (hBeval i hb).1)
  have hRev (i : Fin 18) (hi : i ∉ E) :
      dot (d.a i) q ≠ 0 ∨ dot (d.a i) p ≠ 0 ∨ dot (d.a i) x ≠ 0 := by
    rcases hNoZero i hi with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  obtain ⟨y₂,z₂,hy₂,hz₂,hy₂S,hz₂S⟩ := zorn_reducible_pair_supplies_full_opposing_supports d hA hB hC
    E hE q p x hq hSepQ hq0 hp0 hx0 ((zornPolar_symm q p).trans hpq) hqx
    (fun i hi => ⟨(hEz i hi).2.1,(hEz i hi).1,(hEz i hi).2.2⟩) hRev hDouble
  have hContradiction (b : Fin 18 → Vec 8 F) (W : Submodule F (Vec 8 F))
      (hAct : ∀ v ∈ W, v ≠ 0 → (activeVectorLabels b v).card ≠ 6 ∧ (activeVectorLabels b v).card ≠ 7 ∧
        ((activeVectorLabels b v).card = 8 → finrank F (labelSpan (F := F) d.a (activeVectorLabels b v)) ≤ 6))
      (u v : Vec 8 F) (hu : u ∈ W) (hv : v ∈ W) (huc : (activeVectorLabels b u).card = 4)
      (hAu : A ⊆ activeVectorLabels b u) (huS : activeVectorLabels b u ⊆ E ∪ A)
      (hvS : activeVectorLabels b v = E ∪ B) : False := by
    let E₀ := activeVectorLabels b u \ A
    have hE₀ : E₀.card = 3 := by
      change (activeVectorLabels b u \ A).card = 3
      rw [Finset.card_sdiff_of_subset hAu,huc,hSingle]
    have hSub : E₀ ⊆ E := by
      intro i hi
      obtain ⟨hiU,hiA⟩ := Finset.mem_sdiff.mp hi
      exact (Finset.mem_union.mp (huS hiU)).resolve_right hiA
    have hEq : activeVectorLabels b u = E₀ ∪ A := (Finset.sdiff_union_of_subset hAu).symm
    exact singleton_and_pair_generators_impossible d.a b W E₀ E A B hE₀ hE hSingle hDouble hSub hEA hEB hAB q p
      (fun i hi => ⟨(hEz i hi).2.1,(hEz i hi).1⟩) hAeval hBeval hA.five hAct u v hu hv hEq hvS
  obtain ⟨_,hNoB,hNoC⟩ := zorn_exclude_null_activities_all_modes d hA hB hC
  rcases zorn_singleton_group_has_opposing_short_support d hA hB hC E hE p q x hp hSepP hp0 hq0 hx0 hpq hpx
    hEz hNoZero hSingle with ⟨y₁,hy₁,_,hy₁c,hAy,hYSub⟩ | ⟨z₁,hz₁,_,hz₁c,hAz,hZSub⟩
  · apply hContradiction d.b Y ?_ y₁ y₂ hy₁ hy₂ hy₁c hAy hYSub hy₂S
    intro v hv hvN
    have hv0 := active_second_kernel_totallySingular d hx v hv
    obtain ⟨_,h6,h7⟩ := hNoB v hvN hv0
    exact ⟨h6,h7,fun h8 => (zorn_second_null_eight_label_exact_ranks d hvN hv0 h8).1.le⟩
  · apply hContradiction d.c Z ?_ z₁ z₂ hz₁ hz₂ hz₁c hAz hZSub hz₂S
    intro v hv hvN
    have hv0 := active_output_kernel_totallySingular d hx v hv
    obtain ⟨_,h6,h7⟩ := hNoC v hvN hv0
    refine ⟨h6,h7,fun h8 => ?_⟩
    let D := d.toZornTrilinear.swapSecondThird.swapFirstSecond.toCoordinate
    let e := zornOutputCycleInputEquiv (F := F)
    have hDv : activeLabels D (e v) = activeVectorLabels d.c v := (zorn_cycle_output_to_first_supports d 0 0 v).1
    have hvE : e v ≠ 0 := fun h => hvN (e.injective (h.trans (map_zero e).symm))
    have hvNorm := (zorn_output_cycle_input_equiv_norm v).trans hv0
    have hRank := (zorn_null_eight_label_exact_ranks D (e v) hvE hvNorm (hDv.symm ▸ h8)).1
    have hEq : D.b = d.a := by
      funext i
      change polarDualCoordinates (zornConjugate (zornConjugate (polarDualCoordinates (d.a i)))) = d.a i
      rw [zornConjugate_involutive,polarDualCoordinates_involutive]
    rw [inputRows_rank,hDv,hEq] at hRank
    exact hRank.le

end OctonionRank
