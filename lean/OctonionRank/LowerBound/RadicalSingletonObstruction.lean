import OctonionRank.LowerBound.RadicalShortContractions
import OctonionRank.LowerBound.EightLabelPencils
import OctonionRank.LowerBound.ReducibleOpposingKernels
import OctonionRank.LowerBound.LocalTermActivity

namespace OctonionRank

open Module

variable {F : Type*} [Field F] [CharP F 2] [IsAlgClosed F]

omit [CharP F 2] [IsAlgClosed F] in
private theorem polar_dual_coordinates_ne_zero {z : Vec 8 F} (hz : z ≠ 0) :
    polarDualCoordinates z ≠ 0 := by
  intro he
  have h := congrArg polarDualCoordinates he
  rw [polarDualCoordinates_involutive] at h
  exact hz (h.trans (polarDualCoordinatesLinear.map_zero))

theorem zorn_second_output_short_supports_intersect
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (y z : Vec 8 F)
    (hy : y ≠ 0) (hz : z ≠ 0) (hyN : zornNorm y = 0) (hzN : zornNorm z = 0)
    (hyA : (activeVectorLabels d.b y).card = 4) (hzA : (activeVectorLabels d.c z).card = 4) :
    ¬ Disjoint (activeVectorLabels d.c z) (activeVectorLabels d.b y) := by
  let D := d.toZornTrilinear.swapSecondThird.swapFirstSecond.toCoordinate
  let E := D.toZornTrilinear.swapSecondThird.toCoordinate
  let z' := zornConjugate (polarDualCoordinates z)
  let y' := polarDualCoordinates (zornConjugate y)
  have hD := zorn_cycle_output_to_first_supports d 0 y z
  have hE := zorn_output_coordinate_supports D z' y'
  have hzSupport : activeLabels E (zornConjugate z') = activeVectorLabels d.c z := hE.1.trans hD.1
  have hySupport : activeVectorLabels E.b (polarDualCoordinates y') = activeVectorLabels d.b y := hE.2.trans hD.2.2
  have hzI' : zornConjugate z' ≠ 0 := zornConjugate_ne_zero (zornConjugate_ne_zero (polar_dual_coordinates_ne_zero hz))
  have hyI : polarDualCoordinates y' ≠ 0 := by
    change polarDualCoordinates (polarDualCoordinates (zornConjugate y)) ≠ 0
    rw [polarDualCoordinates_involutive]
    exact zornConjugate_ne_zero hy
  have hzNorm : zornNorm (zornConjugate z') = 0 := by
    change zornNorm (zornConjugate (zornConjugate (polarDualCoordinates z))) = 0
    rw [zornConjugate_involutive,zornNorm_polarDualCoordinates,hzN]
  have hyNorm : zornNorm (polarDualCoordinates y') = 0 := by
    change zornNorm (polarDualCoordinates (polarDualCoordinates (zornConjugate y))) = 0
    rw [polarDualCoordinates_involutive,zornNorm_conjugate,hyN]
  have h := zorn_opposite_short_supports_intersect E hzI' hyI hzNorm hyNorm
    (hzSupport.symm ▸ hzA) (hySupport.symm ▸ hyA)
  rwa [hzSupport,hySupport] at h

theorem zorn_nine_label_radical_kernel_opposing_dim_le_one
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (x y : Vec 8 F)
    (hx : x ≠ 0) (hNull : zornNorm x = 0) (hxA : (activeLabels d x).card = 9)
    (hy : y ∈ labelKernel d.b (activeLabels d x)) (hy0 : y ≠ 0)
    (hyA : (activeVectorLabels d.b y).card = 4)
    (hLI : LinearIndependent F (fun i : activeVectorLabels d.b y => d.a i.1))
    (hNoFive : ∀ z : Vec 8 F, z ≠ 0 → zornNorm z = 0 → (activeVectorLabels d.c z).card ≠ 5) :
    finrank F (labelKernel d.c (activeLabels d x)) ≤ 1 := by
  classical
  by_contra! hn
  obtain ⟨z,hz,hz0,hzN,hDis⟩ := zorn_opposing_null_kernel_input_disjoint_of_dimension_ge_two
    d x y hx hNull hy hLI (by omega)
  have hB := second_support_disjoint d x y hy
  have hCard := Finset.card_le_card (Finset.subset_univ
    (activeVectorLabels d.c z ∪ (activeLabels d x ∪ activeVectorLabels d.b y)))
  rw [Finset.card_union_of_disjoint hDis,Finset.card_union_of_disjoint hB,hxA,hyA,
    Finset.card_univ,Fintype.card_fin] at hCard
  let D := d.toZornTrilinear.swapSecondThird.swapFirstSecond.toCoordinate
  have hFour := zorn_nonzero_first_active_card_lower D (zornConjugate_ne_zero (polar_dual_coordinates_ne_zero hz0))
  rw [(zorn_cycle_output_to_first_supports d x y z).1] at hFour
  have hNo := hNoFive z hz0 hzN
  have hzA : (activeVectorLabels d.c z).card = 4 := by omega
  have hOpp := zorn_second_output_short_supports_intersect d y z hy0 hz0
    (active_second_kernel_totallySingular d hx y hy) hzN hyA hzA
  apply hOpp
  exact hDis.mono_right Finset.subset_union_right

omit [CharP F 2] in
theorem zorn_singleton_group_has_opposing_short_support
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (hA : ZornFiveIndependentNoSingularSix d.a) (hB : ZornFiveIndependentNoSingularSix d.b)
    (hC : ZornFiveIndependentNoSingularSix d.c)
    (E : Finset (Fin 18)) (hE : E.card = 6) (p q z : Vec 8 F)
    (hp : p ≠ 0) (hSep : ∀ s : F, z ≠ s • p)
    (hp0 : zornNorm p = 0) (hq0 : zornNorm q = 0) (hz0 : zornNorm z = 0)
    (hpq : zornPolar p q = 1) (hpz : zornPolar p z = 0)
    (hEz : ∀ i ∈ E, dot (d.a i) p = 0 ∧ dot (d.a i) q = 0 ∧ dot (d.a i) z = 0)
    (hNoZero : ∀ i ∉ E, dot (d.a i) p ≠ 0 ∨ dot (d.a i) q ≠ 0 ∨ dot (d.a i) z ≠ 0)
    [DecidableEq F]
    (hSingle : ((Finset.univ \ E).filter fun i => dot (d.a i) p = 0 ∧ dot (d.a i) z = 0).card = 1) :
    let A := (Finset.univ \ E).filter fun i => dot (d.a i) p = 0 ∧ dot (d.a i) z = 0
    (∃ y ∈ labelKernel d.b (activeLabels d z), y ≠ 0 ∧ (activeVectorLabels d.b y).card = 4 ∧
      A ⊆ activeVectorLabels d.b y ∧ activeVectorLabels d.b y ⊆ E ∪ A) ∨
    (∃ t ∈ labelKernel d.c (activeLabels d z), t ≠ 0 ∧ (activeVectorLabels d.c t).card = 4 ∧
      A ⊆ activeVectorLabels d.c t ∧ activeVectorLabels d.c t ⊆ E ∪ A) := by
  classical
  dsimp only
  let L := Finset.univ \ E
  let A := L.filter fun i => dot (d.a i) p = 0 ∧ dot (d.a i) z = 0
  let K := L \ A
  let Y := labelKernel d.b K
  let Z := labelKernel d.c K
  obtain ⟨hDim,hY,hZ,hSuppY,hSuppZ⟩ := zorn_reducible_group_opposing_kernels d E hE p q z hp hSep
    hp0 hq0 hz0 hpq hpz hEz hNoZero
  change finrank F Y + finrank F Z = A.card at hDim
  change A.card = 1 at hSingle
  have hReg : zornNorm (p+q) ≠ 0 := by simp [zornNorm_add,hp0,hq0,hpq]
  have hLocal (i : Fin 18) (hi : i ∈ E) : dot (d.a i) (p+q) = 0 := by
    change dotLinear (d.a i) (p+q) = 0
    rw [map_add,show dotLinear (d.a i) p = 0 from (hEz _ hi).1,
      show dotLinear (d.a i) q = 0 from (hEz _ hi).2.1,zero_add]
  have hEqSingleton (i : Fin 18) (hi : i ∈ A) : A = {i} :=
    (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hi)
      (by rw [hSingle,Finset.card_singleton])).symm
  have hSubset : activeLabels d z ⊆ K := by
    intro i hi
    have he := (mem_activeLabels _ _ _).mp hi
    have hiL : i ∈ L := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun h => he (hEz i h).2.2⟩
    exact Finset.mem_sdiff.mpr ⟨hiL,fun h => he (Finset.mem_filter.mp h).2.2⟩
  have hSeven : (E ∪ A).card ≤ 7 := (Finset.card_union_le _ _).trans (by rw [hE,hSingle])
  obtain ⟨_,hNoB,hNoC⟩ := zorn_exclude_null_activities_all_modes d hA hB hC
  have hOne : 0 < finrank F Y ∨ 0 < finrank F Z := by omega
  rcases hOne with hh | hh
  · obtain ⟨y',hy'⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := F) (M := Y)).mp hh
    let y : Vec 8 F := y'.1
    have hy : y ∈ Y := y'.2
    have hy0 : y ≠ 0 := fun he => hy' (Subtype.ext he)
    have hyK : y ∈ labelKernel d.b (activeLabels d z) :=
      (mem_labelKernel _ _ _).mpr (fun i hi => (mem_labelKernel _ _ _).mp hy i (hSubset hi))
    have hSub : activeVectorLabels d.b y ⊆ E ∪ A := fun i hi =>
      hSuppY ((mem_subspaceSupport _ _ _).mpr ⟨y,hy,(mem_activeVectorLabels _ _ _).mp hi⟩)
    have hUB : (activeVectorLabels d.b y).card ≤ 7 := (Finset.card_le_card hSub).trans hSeven
    let D := d.toZornTrilinear.swapFirstSecond.toCoordinate
    have hLB := zorn_nonzero_first_active_card_lower D (zornConjugate_ne_zero hy0)
    rw [zorn_swapFirstSecond_active d y] at hLB
    obtain ⟨h5,h6,h7⟩ := hNoB y hy0 (hY y hy)
    obtain ⟨i,hiE,hi⟩ := zorn_local_nonzero_input_has_activity d E (p+q) hReg hLocal y hy0
    have hAi := (Finset.mem_union.mp (hSub hi)).resolve_left hiE
    have hIn : A ⊆ activeVectorLabels d.b y := (hEqSingleton i hAi).symm ▸ Finset.singleton_subset_iff.mpr hi
    exact Or.inl ⟨y,hyK,hy0,by omega,hIn,hSub⟩
  · obtain ⟨t',ht'⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := F) (M := Z)).mp hh
    let t : Vec 8 F := t'.1
    have ht : t ∈ Z := t'.2
    have ht0 : t ≠ 0 := fun he => ht' (Subtype.ext he)
    have htK : t ∈ labelKernel d.c (activeLabels d z) :=
      (mem_labelKernel _ _ _).mpr (fun i hi => (mem_labelKernel _ _ _).mp ht i (hSubset hi))
    have hSub : activeVectorLabels d.c t ⊆ E ∪ A := fun i hi =>
      hSuppZ ((mem_subspaceSupport _ _ _).mpr ⟨t,ht,(mem_activeVectorLabels _ _ _).mp hi⟩)
    have hUB : (activeVectorLabels d.c t).card ≤ 7 := (Finset.card_le_card hSub).trans hSeven
    let D := d.toZornTrilinear.swapSecondThird.swapFirstSecond.toCoordinate
    have hLB := zorn_nonzero_first_active_card_lower D (zornConjugate_ne_zero (polar_dual_coordinates_ne_zero ht0))
    rw [(zorn_cycle_output_to_first_supports d 0 0 t).1] at hLB
    obtain ⟨h5,h6,h7⟩ := hNoC t ht0 (hZ t ht)
    obtain ⟨i,hiE,hi⟩ := zorn_local_nonzero_output_has_activity d E (p+q) hReg hLocal t ht0
    have hAi := (Finset.mem_union.mp (hSub hi)).resolve_left hiE
    have hIn : A ⊆ activeVectorLabels d.c t := (hEqSingleton i hAi).symm ▸ Finset.singleton_subset_iff.mpr hi
    exact Or.inr ⟨t,htK,ht0,by omega,hIn,hSub⟩

theorem zorn_output_kernel_min_activity_of_eight
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    {x z : Vec 8 F} (hx : x ≠ 0) (hxN : zornNorm x = 0) (hxA : (activeLabels d x).card = 8)
    (hz : z ∈ labelKernel d.c (activeLabels d x)) (hz0 : z ≠ 0)
    (hNoB : ∀ y : Vec 8 F, y ≠ 0 → zornNorm y = 0 →
      (activeVectorLabels d.b y).card ≠ 5 ∧ (activeVectorLabels d.b y).card ≠ 6)
    (hNoC : ∀ y : Vec 8 F, y ≠ 0 → zornNorm y = 0 →
      (activeVectorLabels d.c y).card ≠ 5 ∧ (activeVectorLabels d.c y).card ≠ 6 ∧
        (activeVectorLabels d.c y).card ≠ 7) :
    8 ≤ (activeVectorLabels d.c z).card := by
  let D := d.toZornTrilinear.swapSecondThird.toCoordinate
  obtain ⟨hX,hZ⟩ := zorn_output_coordinate_supports d x z
  have hDout (v : Vec 8 F) : activeVectorLabels D.c v = activeVectorLabels d.b (polarDualCoordinates v) := by
    ext i
    rw [mem_activeVectorLabels,mem_activeVectorLabels]
    change dot (polarDualCoordinates (d.b i)) v ≠ 0 ↔ _
    simp only [dot_polarDualCoordinates,polarDualCoordinates_involutive,zornPolar_polarDualCoordinates]
  have hz' : polarDualCoordinates z ∈ labelKernel D.b (activeLabels D (zornConjugate x)) := by
    apply (mem_labelKernel _ _ _).mpr
    intro i hi
    by_contra hn
    have hMem := (mem_activeVectorLabels _ _ _).mpr hn
    rw [hZ] at hMem
    exact (mem_activeVectorLabels _ _ _).mp hMem ((mem_labelKernel _ _ _).mp hz _ (hX ▸ hi))
  have hSecond (v : Vec 8 F) (hv : v ≠ 0) (hv0 : zornNorm v = 0) :
      (activeVectorLabels D.b v).card ≠ 5 ∧ (activeVectorLabels D.b v).card ≠ 6 ∧
        (activeVectorLabels D.b v).card ≠ 7 := by
    have h := (zorn_output_coordinate_supports d x (polarDualCoordinates v)).2
    rw [polarDualCoordinates_involutive] at h
    rw [h]
    exact hNoC _ (polar_dual_coordinates_ne_zero hv) (by rwa [zornNorm_polarDualCoordinates])
  have hThird (v : Vec 8 F) (hv : v ≠ 0) (hv0 : zornNorm v = 0) :
      (activeVectorLabels D.c v).card ≠ 5 ∧ (activeVectorLabels D.c v).card ≠ 6 := by
    rw [hDout]
    exact hNoB _ (polar_dual_coordinates_ne_zero hv) (by rwa [zornNorm_polarDualCoordinates])
  have h := zorn_second_kernel_min_activity D (zornConjugate_ne_zero hx) (by rwa [zornNorm_conjugate])
    (hX.symm ▸ hxA) hSecond hThird hz' (polar_dual_coordinates_ne_zero hz0)
  rwa [hZ] at h

theorem zorn_singleton_group_excludes_eight_active_radical
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (hA : ZornFiveIndependentNoSingularSix d.a) (hB : ZornFiveIndependentNoSingularSix d.b)
    (hC : ZornFiveIndependentNoSingularSix d.c)
    (E : Finset (Fin 18)) (hE : E.card = 6) (p q z : Vec 8 F)
    (hp : p ≠ 0) (hz : z ≠ 0) (hSep : ∀ s : F, z ≠ s • p)
    (hp0 : zornNorm p = 0) (hq0 : zornNorm q = 0) (hz0 : zornNorm z = 0)
    (hpq : zornPolar p q = 1) (hpz : zornPolar p z = 0)
    (hEz : ∀ i ∈ E, dot (d.a i) p = 0 ∧ dot (d.a i) q = 0 ∧ dot (d.a i) z = 0)
    (hNoZero : ∀ i ∉ E, dot (d.a i) p ≠ 0 ∨ dot (d.a i) q ≠ 0 ∨ dot (d.a i) z ≠ 0)
    [DecidableEq F]
    (hSingle : ((Finset.univ \ E).filter fun i => dot (d.a i) p = 0 ∧ dot (d.a i) z = 0).card = 1) :
    (activeLabels d z).card ≠ 8 := by
  intro hEight
  obtain ⟨_,hNoB,hNoC⟩ := zorn_exclude_null_activities_all_modes d hA hB hC
  rcases zorn_singleton_group_has_opposing_short_support d hA hB hC E hE p q z hp hSep hp0 hq0 hz0 hpq hpz
    hEz hNoZero hSingle with ⟨y,hy,hy0,hyA,_,_⟩ | ⟨t,ht,ht0,htA,_,_⟩
  · have h := zorn_second_kernel_min_activity d hz hz0 hEight hNoB
      (fun x hx hx0 => ⟨(hNoC x hx hx0).1,(hNoC x hx hx0).2.1⟩) hy hy0
    omega
  · have h := zorn_output_kernel_min_activity_of_eight d hz hz0 hEight ht ht0
      (fun x hx hx0 => ⟨(hNoB x hx hx0).1,(hNoB x hx hx0).2.1⟩) hNoC
    omega

end OctonionRank
