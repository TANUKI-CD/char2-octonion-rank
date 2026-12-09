import OctonionRank.LowerBound.SixCircuitGeometry
import OctonionRank.LowerBound.EightLabelPencils

namespace OctonionRank

open Module

variable {F : Type*} [Field F] [CharP F 2] [IsAlgClosed F]

omit [CharP F 2] [IsAlgClosed F] in
theorem label_not_in_two_column_support {r : ℕ}
    (a : Fin r → Vec 8 F) (p z : Vec 8 F) (i : Fin r)
    (hp : dot (a i) p = 0) (hz : dot (a i) z = 0) :
    i ∉ subspaceSupport a (zornTangentColumns p z).mulVecLin.range := by
  intro h
  obtain ⟨_,⟨u,rfl⟩,he⟩ := (mem_subspaceSupport _ _ _).mp h
  apply he
  change dotLinear (a i) ((zornTangentColumns p z).mulVec u) = 0
  rw [nullPlaneColumns_mulVec,map_add,map_smul,map_smul]
  change u 0 • dot (a i) p + u 1 • dot (a i) z = 0
  rw [hp,hz,smul_zero,smul_zero,add_zero]

omit [CharP F 2] [IsAlgClosed F] in
theorem zorn_reducible_radical_exception_is_pure
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (p q z : Vec 8 F) (hp : zornNorm p = 0) (hq : zornNorm q = 0)
    (hpq : zornPolar p q = 1) (hpz : zornPolar p z = 0) (hqz : zornPolar q z = 0)
    (hz : zornNorm z = 0) (hz0 : z ≠ 0) (E : Finset (Fin 18)) (hE : E.card = 6)
    (hEz : ∀ i ∈ E, dot (d.a i) p = 0 ∧ dot (d.a i) q = 0 ∧ dot (d.a i) z = 0)
    (i : Fin 18) (hi : i ∉ E) (hiz : dot (d.a i) z = 0) :
    dot (d.a i) p = 0 ∨ dot (d.a i) q = 0 := by
  classical
  by_contra! h
  let a := dot (d.a i) p
  let b := dot (d.a i) q
  let u := b • p - a • q
  have hu : zornNorm u ≠ 0 := by
    change zornNorm (b • p - a • q) ≠ 0
    rw [sub_eq_add_neg,← neg_smul,zornNorm_add,zornNorm_smul,zornNorm_smul,hp,hq,mul_zero,mul_zero,
      zero_add,zero_add,zornPolar_smul_left,zornPolar_smul_right,hpq,mul_one]
    exact mul_ne_zero h.2 (neg_ne_zero.mpr h.1)
  have hPolar : zornPolar u z = 0 := by
    change zornPolar (b • p - a • q) z = 0
    rw [zornPolar_sub_left,zornPolar_smul_left,zornPolar_smul_left,hpz,hqz,mul_zero,mul_zero,sub_zero]
  have hU (j : Fin 18) (hj : j ∈ E) : dot (d.a j) u = 0 := by
    change dotLinear (d.a j) (b • p - a • q) = 0
    rw [map_sub,map_smul,map_smul]
    change b • dot (d.a j) p - a • dot (d.a j) q = 0
    rw [(hEz j hj).1,(hEz j hj).2.1,smul_zero,smul_zero,sub_zero]
  have hiU : dot (d.a i) u = 0 := by
    change dotLinear (d.a i) (b • p - a • q) = 0
    rw [map_sub,map_smul,map_smul]
    change b * a - a * b = 0
    ring
  let U := (zornTangentColumns u z).mulVecLin.range
  have hSub : subspaceSupport d.a U ⊆ (Finset.univ \ E).erase i := by
    intro j hj
    refine Finset.mem_erase.mpr ⟨?_,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩⟩
    · rintro rfl
      exact label_not_in_two_column_support d.a u z _ hiU hiz hj
    · intro hjE
      exact label_not_in_two_column_support d.a u z j (hU j hjE) (hEz j hjE).2.2 hj
  have hCard := Finset.card_le_card hSub
  rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hi⟩),
    Finset.card_sdiff_of_subset (Finset.subset_univ E),Finset.card_univ,Fintype.card_fin,hE] at hCard
  have hLower := (zorn_tangent_pair_restriction_lower hu hz0 hz hPolar).trans
    (restriction_rank_le_subspaceSupport d (zornTangentColumns u z))
  change 12 ≤ (subspaceSupport d.a U).card at hLower
  omega

theorem zorn_reducible_radical_group_card_le_three [DecidableEq F]
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (p z : Vec 8 F) (hp : p ≠ 0) (hInd : ∀ s : F, z ≠ s • p)
    (hp0 : zornNorm p = 0) (hz0 : zornNorm z = 0) (hpz : zornPolar p z = 0)
    (E : Finset (Fin 18)) (hE : E.card = 6)
    (hEz : ∀ i ∈ E, dot (d.a i) p = 0 ∧ dot (d.a i) z = 0)
    (hNoA : ∀ x : Vec 8 F, x ≠ 0 → zornNorm x = 0 →
      (activeLabels d x).card ≠ 5 ∧ (activeLabels d x).card ≠ 6 ∧ (activeLabels d x).card ≠ 7)
    (hNoB : ∀ x : Vec 8 F, x ≠ 0 → zornNorm x = 0 →
      (activeVectorLabels d.b x).card ≠ 5 ∧ (activeVectorLabels d.b x).card ≠ 6 ∧
      (activeVectorLabels d.b x).card ≠ 7)
    (hNoC : ∀ x : Vec 8 F, x ≠ 0 → zornNorm x = 0 →
      (activeVectorLabels d.c x).card ≠ 5 ∧ (activeVectorLabels d.c x).card ≠ 6) :
    ((Finset.univ \ E).filter fun i => dot (d.a i) p = 0 ∧ dot (d.a i) z = 0).card ≤ 3 := by
  classical
  let M := zornTangentColumns p z
  let U := M.mulVecLin.range
  let L := Finset.univ \ E
  let J := L.filter fun i => dot (d.a i) p = 0 ∧ dot (d.a i) z = 0
  have hCol : M.col = ![p,z] := by
    funext j i
    fin_cases j <;> rfl
  have hLI : LinearIndependent F M.col := by
    rw [hCol,linearIndependent_fin2]
    refine ⟨(fun he => hInd 0 (by simpa using he)),fun s h => ?_⟩
    change s • z = p at h
    have hs : s ≠ 0 := by
      intro hs
      rw [hs,zero_smul] at h
      exact hp h.symm
    apply hInd s⁻¹
    rw [← h,smul_smul,inv_mul_cancel₀ hs,one_smul]
  have hU : finrank F U = 2 := by
    change finrank F M.mulVecLin.range = 2
    rw [Matrix.range_mulVecLin,finrank_span_eq_card hLI,Fintype.card_fin]
  have hSing : TotallySingular U := by
    rintro _ ⟨u,rfl⟩
    change zornNorm (M.mulVec u) = 0
    rw [nullPlaneColumns_mulVec,zornNorm_add,zornNorm_smul,zornNorm_smul,hp0,hz0,
      zornPolar_smul_left,zornPolar_smul_right,hpz]
    ring
  have hLow := zorn_null_pencil_support_ge_nine d U hU hSing hNoA hNoB hNoC
  have hSub : subspaceSupport d.a U ⊆ L \ J := by
    intro j hj
    have hL : j ∈ L := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun h =>
      label_not_in_two_column_support d.a p z j (hEz j h).1 (hEz j h).2 hj⟩
    exact Finset.mem_sdiff.mpr ⟨hL,fun h =>
      label_not_in_two_column_support d.a p z j (Finset.mem_filter.mp h).2.1
        (Finset.mem_filter.mp h).2.2 hj⟩
  have hHi := Finset.card_le_card hSub
  have hL : L.card = 12 := by
    change (Finset.univ \ E).card = _
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ E),Finset.card_univ,Fintype.card_fin,hE]
  rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _),hL] at hHi
  change (subspaceSupport d.a U).card ≤ 12 - J.card at hHi
  change J.card ≤ 3
  omega

theorem zorn_reducible_radical_groups_partition [DecidableEq F]
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (E : Finset (Fin 18)) (hE : ZornSixLabelCircuit d.a E)
    (p q z : Vec 8 F) (hp : p ∈ labelKernel d.a E) (hq : q ∈ labelKernel d.a E)
    (hz : z ∈ labelKernel d.a E) (hzN : z ≠ 0)
    (hp0 : zornNorm p = 0) (hq0 : zornNorm q = 0) (hz0 : zornNorm z = 0)
    (hpq : zornPolar p q = 1) (hpz : zornPolar p z = 0) (hqz : zornPolar q z = 0)
    (hFrame : ∀ x ∈ labelKernel d.a E, ∃ a b c : F, x = a • p + b • q + c • z)
    (hNoA : ∀ x : Vec 8 F, x ≠ 0 → zornNorm x = 0 →
      (activeLabels d x).card ≠ 5 ∧ (activeLabels d x).card ≠ 6 ∧ (activeLabels d x).card ≠ 7)
    (hNoB : ∀ x : Vec 8 F, x ≠ 0 → zornNorm x = 0 →
      (activeVectorLabels d.b x).card ≠ 5 ∧ (activeVectorLabels d.b x).card ≠ 6 ∧
      (activeVectorLabels d.b x).card ≠ 7)
    (hNoC : ∀ x : Vec 8 F, x ≠ 0 → zornNorm x = 0 →
      (activeVectorLabels d.c x).card ≠ 5 ∧ (activeVectorLabels d.c x).card ≠ 6) :
    let L := Finset.univ \ E
    let A := L.filter fun i => dot (d.a i) p = 0 ∧ dot (d.a i) z = 0
    let B := L.filter fun i => dot (d.a i) q = 0 ∧ dot (d.a i) z = 0
    Disjoint A B ∧ A ∪ B = L \ activeLabels d z ∧
      A.card ≤ 3 ∧ B.card ≤ 3 ∧ A.card + B.card ≤ 4 := by
  classical
  let W := labelKernel d.a E
  let L := Finset.univ \ E
  let A := L.filter fun i => dot (d.a i) p = 0 ∧ dot (d.a i) z = 0
  let B := L.filter fun i => dot (d.a i) q = 0 ∧ dot (d.a i) z = 0
  have hCard := hE.1
  have hW : finrank F W = 3 := by
    have h := labelKernel_finrank d.a E
    change finrank F W + _ = _ at h
    have hr := hE.2.1
    omega
  have hL : L.card = 12 := by
    change (Finset.univ \ E).card = _
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ E),Finset.card_univ,Fintype.card_fin,hCard]
  have hpq0 : zornNorm (p+q) ≠ 0 := by
    rw [zornNorm_add,hp0,hq0,hpq,zero_add,zero_add]
    exact one_ne_zero
  have hSupport : subspaceSupport d.a W = L := by
    apply Finset.eq_of_subset_of_card_le (subspaceSupport_labelKernel_subset d.a E)
    change L.card ≤ (subspaceSupport d.a W).card
    rw [hL]
    have h := zorn_nonnul_subspace_support_lower d W (by omega) (p+q) (W.add_mem hp hq) hpq0
    omega
  have hEzero (i : Fin 18) (hi : i ∈ E) :
      dot (d.a i) p = 0 ∧ dot (d.a i) q = 0 ∧ dot (d.a i) z = 0 :=
    ⟨(mem_labelKernel _ _ _).mp hp i hi,(mem_labelKernel _ _ _).mp hq i hi,
      (mem_labelKernel _ _ _).mp hz i hi⟩
  have hDis : Disjoint A B := by
    refine Finset.disjoint_left.mpr fun i hi hj => ?_
    obtain ⟨hiL,hiP,hiZ⟩ := Finset.mem_filter.mp hi
    have hiQ := (Finset.mem_filter.mp hj).2.1
    obtain ⟨x,hx,hn⟩ := (mem_subspaceSupport _ _ _).mp (hSupport.symm ▸ hiL)
    obtain ⟨a,b,c,rfl⟩ := hFrame x hx
    apply hn
    change dotLinear (d.a i) (a • p + b • q + c • z) = 0
    rw [map_add,map_add,map_smul,map_smul,map_smul]
    change a * dot (d.a i) p + b * dot (d.a i) q + c * dot (d.a i) z = 0
    simp [hiP,hiQ,hiZ]
  have hPart : A ∪ B = L \ activeLabels d z := by
    ext i
    rw [Finset.mem_union,Finset.mem_sdiff]
    constructor
    · rintro (ha | hb)
      · exact ⟨(Finset.mem_filter.mp ha).1,fun h => (mem_activeLabels _ _ _).mp h (Finset.mem_filter.mp ha).2.2⟩
      · exact ⟨(Finset.mem_filter.mp hb).1,fun h => (mem_activeLabels _ _ _).mp h (Finset.mem_filter.mp hb).2.2⟩
    · rintro ⟨hi,hn⟩
      have hiZ : dot (d.a i) z = 0 := by simpa only [mem_activeLabels,not_not] using hn
      have hiE := (Finset.mem_sdiff.mp hi).2
      rcases zorn_reducible_radical_exception_is_pure d p q z hp0 hq0 hpq hpz hqz hz0 hzN
        E hCard hEzero i hiE hiZ with h | h
      · exact Or.inl (Finset.mem_filter.mpr ⟨hi,h,hiZ⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨hi,h,hiZ⟩)
  have hpN : p ≠ 0 := by
    intro he
    simp [he,zornPolar] at hpq
  have hqN : q ≠ 0 := by
    intro he
    simp [he,zornPolar] at hpq
  have hSepP (a : F) : z ≠ a • p := by
    intro h
    rw [h,zornPolar_smul_right,zornPolar_symm q p,hpq,mul_one] at hqz
    exact hzN (by rw [h,hqz,zero_smul])
  have hSepQ (a : F) : z ≠ a • q := by
    intro h
    rw [h,zornPolar_smul_right,hpq,mul_one] at hpz
    exact hzN (by rw [h,hpz,zero_smul])
  have hA : A.card ≤ 3 := zorn_reducible_radical_group_card_le_three d p z hpN hSepP hp0 hz0 hpz
    E hCard (fun i hi => ⟨(hEzero i hi).1,(hEzero i hi).2.2⟩) hNoA hNoB hNoC
  have hB : B.card ≤ 3 := zorn_reducible_radical_group_card_le_three d q z hqN hSepQ hq0 hz0 hqz
    E hCard (fun i hi => (hEzero i hi).2) hNoA hNoB hNoC
  have hActive : activeLabels d z ⊆ L := fun i hi =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun h => (mem_activeLabels _ _ _).mp hi (hEzero i h).2.2⟩
  have hDecomp := congrArg Finset.card hPart
  rw [Finset.card_union_of_disjoint hDis,Finset.card_sdiff_of_subset hActive,hL] at hDecomp
  change A.card + B.card = 12 - (activeLabels d z).card at hDecomp
  obtain ⟨_,h6,h7⟩ := hNoA z hzN hz0
  refine ⟨hDis,hPart,hA,hB,?_⟩
  change A.card + B.card ≤ 4
  omega

end OctonionRank
