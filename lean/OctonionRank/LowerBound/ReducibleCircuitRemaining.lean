import OctonionRank.LowerBound.ReducibleRadicalThreshold
import OctonionRank.LowerBound.RadicalSingletonObstruction
import OctonionRank.LowerBound.ReducibleCircuitThreeExceptional

namespace OctonionRank

variable {F : Type*} [Field F] [CharP F 2] [IsAlgClosed F]

theorem zorn_reducible_six_circuit_radical_group_sizes
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (hA : ZornFiveIndependentNoSingularSix d.a) (hB : ZornFiveIndependentNoSingularSix d.b)
    (hC : ZornFiveIndependentNoSingularSix d.c)
    (E : Finset (Fin 18)) (hE : ZornSixLabelCircuit d.a E)
    (p q z : Vec 8 F) (hp : p ∈ labelKernel d.a E) (hq : q ∈ labelKernel d.a E)
    (hz : z ∈ labelKernel d.a E) (hzN : z ≠ 0)
    (hp0 : zornNorm p = 0) (hq0 : zornNorm q = 0) (hz0 : zornNorm z = 0)
    (hpq : zornPolar p q = 1) (hpz : zornPolar p z = 0) (hqz : zornPolar q z = 0)
    (hFrame : ∀ x ∈ labelKernel d.a E, ∃ a b c : F, x = a • p + b • q + c • z)
    [DecidableEq F] :
    let L := Finset.univ \ E
    let A := L.filter fun i => dot (d.a i) p = 0 ∧ dot (d.a i) z = 0
    let B := L.filter fun i => dot (d.a i) q = 0 ∧ dot (d.a i) z = 0
    ((activeLabels d z).card = 8 ∧ A.card = 2 ∧ B.card = 2) ∨
      ((activeLabels d z).card = 9 ∧ ((A.card = 1 ∧ B.card = 2) ∨ (A.card = 2 ∧ B.card = 1))) := by
  classical
  dsimp only
  let L := Finset.univ \ E
  let A := L.filter fun i => dot (d.a i) p = 0 ∧ dot (d.a i) z = 0
  let B := L.filter fun i => dot (d.a i) q = 0 ∧ dot (d.a i) z = 0
  have hEcard := hE.1
  have hL : L.card = 12 := by
    change (Finset.univ \ E).card = 12
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ E),Finset.card_univ,Fintype.card_fin,hEcard]
  obtain ⟨hNoA,hNoB,hNoC⟩ := zorn_exclude_null_activities_all_modes d hA hB hC
  obtain ⟨hDis,hPart,hAl,hBl,hMax⟩ := zorn_reducible_radical_groups_partition d E hE p q z hp hq hz hzN
    hp0 hq0 hz0 hpq hpz hqz hFrame hNoA hNoB
    (fun x hx hx0 => ⟨(hNoC x hx hx0).1,(hNoC x hx hx0).2.1⟩)
  change A ∪ B = L \ activeLabels d z at hPart
  have hReg : zornNorm (p+q) ≠ 0 := by simp [zornNorm_add,hp0,hq0,hpq]
  obtain ⟨hEzero,hNotAll⟩ := zorn_six_circuit_reducible_frame_evaluations d E hE p q z hp hq hz hReg hFrame
  have hActive : activeLabels d z ⊆ L := fun i hi =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun h => (mem_activeLabels _ _ _).mp hi (hEzero i h).2.2⟩
  have hPartCard := congrArg Finset.card hPart
  rw [Finset.card_union_of_disjoint hDis,Finset.card_sdiff_of_subset hActive,hL] at hPartCard
  change A.card + B.card = 12 - (activeLabels d z).card at hPartCard
  change A.card + B.card ≤ 4 at hMax
  have hAt : (activeLabels d z).card ≤ 12 := (Finset.card_le_card hActive).trans_eq hL
  obtain ⟨hAtMost,hOneGroup⟩ := zorn_reducible_six_circuit_exception_bounds d E hE p q z hp hq hz hzN
    hp0 hq0 hz0 hpq hpz hqz hFrame
  have hpN : p ≠ 0 := fun h => by simp [h,zornPolar] at hpq
  have hqN : q ≠ 0 := fun h => by simp [h,zornPolar] at hpq
  have hSepP (s : F) : z ≠ s • p := by
    intro h
    rw [h,zornPolar_smul_right,zornPolar_symm q p,hpq,mul_one] at hqz
    exact hzN (by rw [h,hqz,zero_smul])
  have hSepQ (s : F) : z ≠ s • q := by
    intro h
    rw [h,zornPolar_smul_right,hpq,mul_one] at hpz
    exact hzN (by rw [h,hpz,zero_smul])
  change A.card ≤ 3 at hAl
  change B.card ≤ 3 at hBl
  change ((activeLabels d z).card = 8 ∧ A.card = 2 ∧ B.card = 2) ∨
    ((activeLabels d z).card = 9 ∧ ((A.card = 1 ∧ B.card = 2) ∨ (A.card = 2 ∧ B.card = 1)))
  by_cases hEight : (activeLabels d z).card = 8
  · have hAne : A.card ≠ 1 := fun hSingle => zorn_singleton_group_excludes_eight_active_radical
      d hA hB hC E hEcard p q z hpN hzN hSepP hp0 hq0 hz0 hpq hpz hEzero hNotAll hSingle hEight
    have hBne : B.card ≠ 1 := fun hSingle => zorn_singleton_group_excludes_eight_active_radical
      d hA hB hC E hEcard q p z hqN hzN hSepQ hq0 hp0 hz0 ((zornPolar_symm q p).trans hpq) hqz
      (fun i hi => ⟨(hEzero i hi).2.1,(hEzero i hi).1,(hEzero i hi).2.2⟩)
      (fun i hi => by rcases hNotAll i hi with h | h | h; exacts [Or.inr (Or.inl h),Or.inl h,Or.inr (Or.inr h)])
      hSingle hEight
    exact Or.inl ⟨hEight,by omega,by omega⟩
  · have hApos : 0 < A.card := by
      by_contra! h
      have hAempty : A = ∅ := Finset.card_eq_zero.mp (by omega)
      have hSub : activeLabels d q ⊆ activeLabels d z := by
        intro i hi
        by_contra hz'
        have ho := (mem_activeLabels _ _ _).mp hi
        have hiL := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun h => ho (hEzero i h).2.1⟩
        have hmem : i ∈ B := by
          have hAB := hPart.symm ▸ (Finset.mem_sdiff.mpr ⟨hiL,hz'⟩ : i ∈ L \ activeLabels d z)
          change i ∈ A ∪ B at hAB
          rwa [hAempty,Finset.empty_union] at hAB
        exact ho (Finset.mem_filter.mp hmem).2.1
      have h := hOneGroup (Or.inr hSub)
      omega
    have hBpos : 0 < B.card := by
      by_contra! h
      have hBempty : B = ∅ := Finset.card_eq_zero.mp (by omega)
      have hSub : activeLabels d p ⊆ activeLabels d z := by
        intro i hi
        by_contra hz'
        have ho := (mem_activeLabels _ _ _).mp hi
        have hiL := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun h => ho (hEzero i h).1⟩
        have hmem : i ∈ A := by
          have hAB := hPart.symm ▸ (Finset.mem_sdiff.mpr ⟨hiL,hz'⟩ : i ∈ L \ activeLabels d z)
          change i ∈ A ∪ B at hAB
          rwa [hBempty,Finset.union_empty] at hAB
        exact ho (Finset.mem_filter.mp hmem).2.1
      have h := hOneGroup (Or.inl hSub)
      omega
    exact Or.inr ⟨by omega,by omega⟩

theorem zorn_reducible_six_circuit_remaining_two_pairs
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (hA : ZornFiveIndependentNoSingularSix d.a) (hB : ZornFiveIndependentNoSingularSix d.b)
    (hC : ZornFiveIndependentNoSingularSix d.c)
    (E : Finset (Fin 18)) (hE : ZornSixLabelCircuit d.a E)
    (p q z : Vec 8 F) (hp : p ∈ labelKernel d.a E) (hq : q ∈ labelKernel d.a E)
    (hz : z ∈ labelKernel d.a E) (hzN : z ≠ 0)
    (hp0 : zornNorm p = 0) (hq0 : zornNorm q = 0) (hz0 : zornNorm z = 0)
    (hpq : zornPolar p q = 1) (hpz : zornPolar p z = 0) (hqz : zornPolar q z = 0)
    (hFrame : ∀ x ∈ labelKernel d.a E, ∃ a b c : F, x = a • p + b • q + c • z)
    [DecidableEq F] :
    let L := Finset.univ \ E
    let A := L.filter fun i => dot (d.a i) p = 0 ∧ dot (d.a i) z = 0
    let B := L.filter fun i => dot (d.a i) q = 0 ∧ dot (d.a i) z = 0
    (activeLabels d z).card = 8 ∧ A.card = 2 ∧ B.card = 2 := by
  classical
  have hShape := zorn_reducible_six_circuit_radical_group_sizes d hA hB hC E hE p q z hp hq hz hzN
    hp0 hq0 hz0 hpq hpz hqz hFrame
  rcases hShape with h | ⟨_,h₂⟩
  · exact h
  exfalso
  have hpN : p ≠ 0 := fun h => by simp [h,zornPolar] at hpq
  have hqN : q ≠ 0 := fun h => by simp [h,zornPolar] at hpq
  have hSepP (s : F) : z ≠ s • p := by
    intro h
    rw [h,zornPolar_smul_right,zornPolar_symm q p,hpq,mul_one] at hqz
    exact hzN (by rw [h,hqz,zero_smul])
  have hSepQ (s : F) : z ≠ s • q := by
    intro h
    rw [h,zornPolar_smul_right,hpq,mul_one] at hpz
    exact hzN (by rw [h,hpz,zero_smul])
  have hReg : zornNorm (p+q) ≠ 0 := by simp [zornNorm_add,hp0,hq0,hpq]
  obtain ⟨hEzero,hNotAll⟩ := zorn_six_circuit_reducible_frame_evaluations d E hE p q z hp hq hz hReg hFrame
  rcases h₂ with ⟨hOne,hTwo⟩ | ⟨hTwo,hOne⟩
  · exact zorn_reducible_three_exceptional_split_impossible d hA hB hC E hE.1 p q z hpN hqN hzN
      hSepP hSepQ hp0 hq0 hz0 hpq hpz hqz hEzero hNotAll hOne hTwo
  · exact zorn_reducible_three_exceptional_split_impossible d hA hB hC E hE.1 q p z hqN hpN hzN
      hSepQ hSepP hq0 hp0 hz0 ((zornPolar_symm q p).trans hpq) hqz hpz
      (fun i hi => ⟨(hEzero i hi).2.1,(hEzero i hi).1,(hEzero i hi).2.2⟩)
      (fun i hi => by rcases hNotAll i hi with h | h | h; exacts [Or.inr (Or.inl h),Or.inl h,Or.inr (Or.inr h)])
      hOne hTwo

end OctonionRank
