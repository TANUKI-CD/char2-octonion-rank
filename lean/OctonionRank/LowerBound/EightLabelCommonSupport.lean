import OctonionRank.LowerBound.OppositeImageRanks
import OctonionRank.LowerBound.ReducibleCircuitTwoPairs

namespace OctonionRank

open Module
open scoped BigOperators

variable {F : Type*} [Field F]

theorem zorn_second_product_mem_active_output_span {r : ℕ}
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) r) (u y : Vec 8 F) :
    zorn u y ∈ labelSpan (F := F) d.c (activeVectorLabels d.b y) := by
  classical
  rw [zorn_evaluated_term_sum d]
  apply Submodule.sum_mem
  intro i _
  by_cases hi : i ∈ activeVectorLabels d.b y
  · apply Submodule.smul_mem
    exact Submodule.subset_span ⟨i,hi,rfl⟩
  · have h : dot (d.b i) y = 0 := by simpa only [mem_activeVectorLabels,not_not] using hi
    rw [h,mul_zero,zero_smul]
    exact Submodule.zero_mem _

theorem zorn_product_ne_zero_of_independent_contained_support {r : ℕ}
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) r) (x y : Vec 8 F)
    (hNonempty : (activeVectorLabels d.b y).Nonempty) (hSub : activeVectorLabels d.b y ⊆ activeLabels d x)
    (hLI : LinearIndependent F (fun i : activeVectorLabels d.b y => d.c i.1)) : zorn x y ≠ 0 := by
  classical
  intro h
  rw [zorn_evaluated_term_sum d] at h
  let I := activeVectorLabels d.b y
  let f (i : Fin r) := (dot (d.a i) x * dot (d.b i) y) • d.c i
  have hSubsum : ∑ i ∈ I, f i = ∑ i, f i := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    have he : dot (d.b i) y = 0 := by simpa only [I,mem_activeVectorLabels,not_not] using hi
    simp [f,he]
  have hSum : (∑ i : I, (dot (d.a i.1) x * dot (d.b i.1) y) • d.c i.1) = 0 := by
    change (∑ i : I, f i.1) = 0
    rw [Finset.sum_coe_sort I f,hSubsum]
    exact h
  obtain ⟨i,hi⟩ := hNonempty
  have hv := Fintype.linearIndependent_iff.mp hLI _ hSum ⟨i,hi⟩
  exact mul_ne_zero ((mem_activeLabels _ _ _).mp (hSub hi)) ((mem_activeVectorLabels _ _ _).mp hi) hv

theorem zorn_product_zero_of_disjoint_supports {r : ℕ}
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) r) (x y : Vec 8 F)
    (h : Disjoint (activeLabels d x) (activeVectorLabels d.b y)) : zorn x y = 0 := by
  rw [zorn_evaluated_term_sum d]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i ∈ activeLabels d x
  · have hb : dot (d.b i) y = 0 := by
      simpa only [mem_activeVectorLabels,not_not] using (Finset.disjoint_left.mp h hi)
    rw [hb,mul_zero,zero_smul]
  · have ha : dot (d.a i) x = 0 := by simpa only [mem_activeLabels,not_not] using hi
    rw [ha,zero_mul,zero_smul]

theorem zorn_left_input_null_of_zero_product {x y : Vec 8 F} (hy : y ≠ 0) (h : zorn x y = 0) :
    zornNorm x = 0 := by
  have he := congrArg (zornConjugateLinear (F := F)) h
  rw [map_zero] at he
  change zornConjugate (zorn x y) = 0 at he
  rw [zorn_conjugate_product] at he
  have hn := zornNorm_eq_zero_of_mul_eq_zero_right (zornConjugate_ne_zero hy) he
  rwa [zornNorm_conjugate] at hn

variable [CharP F 2] [IsAlgClosed F]

theorem zorn_second_input_on_eight_support_norm_and_product
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (x y : Vec 8 F) (hx : x ≠ 0) (hx0 : zornNorm x = 0) (hy : y ≠ 0) (hxS : (activeLabels d x).card = 8)
    (hSub : activeVectorLabels d.b y ⊆ activeLabels d x) :
    zornNorm y = 0 ∧ zorn x y = 0 := by
  classical
  let V := labelSpan (F := F) d.c (activeLabels d x)
  have hRank := (zorn_null_eight_label_exact_ranks d x hx hx0 hxS).2
  rw [outputColumns_rank] at hRank
  have hV : finrank F V = 6 := hRank
  have hL : (zornLeft x).range ≤ V := (zorn_first_output_range_le d x).trans_eq (outputColumns_range_eq_labelSpan d _)
  have hR : (zornRight y).range ≤ V := by
    rintro _ ⟨t,rfl⟩
    exact labelSpan_mono (F := F) d.c hSub (zorn_second_product_mem_active_output_span d t y)
  have hy0 : zornNorm y = 0 := by
    by_contra! h
    have hTop : (zornRight y).range = ⊤ := LinearMap.range_eq_top.mpr (zornRightEquiv y h).surjective
    have hh := Submodule.finrank_mono hR
    rw [hTop,finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_fin,hV] at hh
    omega
  have hProduct := zorn_opposite_images_in_six_space_force_zero_product x y hx hy hx0 hy0 V hV.le
    (fun u => hL (LinearMap.mem_range_self _ u)) (fun u => hR (LinearMap.mem_range_self _ u))
  exact ⟨hy0,hProduct⟩

theorem zorn_nonzero_second_input_on_eight_support
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (hA : ZornFiveIndependentNoSingularSix d.a) (hB : ZornFiveIndependentNoSingularSix d.b)
    (hC : ZornFiveIndependentNoSingularSix d.c)
    (x y : Vec 8 F) (hx : x ≠ 0) (hx0 : zornNorm x = 0) (hy : y ≠ 0) (hxS : (activeLabels d x).card = 8)
    (hSub : activeVectorLabels d.b y ⊆ activeLabels d x) :
    zornNorm y = 0 ∧ activeVectorLabels d.b y = activeLabels d x ∧ zorn x y = 0 := by
  classical
  obtain ⟨hy0,hProduct⟩ := zorn_second_input_on_eight_support_norm_and_product d x y hx hx0 hy hxS hSub
  obtain ⟨_,hNoB,_⟩ := zorn_exclude_null_activities_all_modes d hA hB hC
  obtain ⟨h5,h6,h7⟩ := hNoB y hy hy0
  let D := d.toZornTrilinear.swapFirstSecond.toCoordinate
  have hLower := zorn_nonzero_first_active_card_lower D (zornConjugate_ne_zero hy)
  rw [zorn_swapFirstSecond_active d y] at hLower
  have hNeFour : (activeVectorLabels d.b y).card ≠ 4 := by
    intro h
    have hLI := label_independent_of_five_wise d.c hC.five (activeVectorLabels d.b y) (by omega)
    exact zorn_product_ne_zero_of_independent_contained_support d x y (Finset.card_pos.mp (by omega)) hSub hLI hProduct
  exact ⟨hy0,Finset.eq_of_subset_of_card_le hSub (by omega),hProduct⟩

theorem zorn_output_input_on_eight_support_norm_and_contraction
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (x z : Vec 8 F) (hx : x ≠ 0) (hx0 : zornNorm x = 0) (hz : z ≠ 0) (hxS : (activeLabels d x).card = 8)
    (hSub : activeVectorLabels d.c z ⊆ activeLabels d x) :
    zornNorm z = 0 ∧ ∀ y, dot z (zorn x y) = 0 := by
  let D := d.toZornTrilinear.swapSecondThird.toCoordinate
  obtain ⟨hX,hZ⟩ := zorn_output_coordinate_supports d x z
  have hz' : polarDualCoordinates z ≠ 0 := fun h => by
    have he := congrArg polarDualCoordinates h
    rw [polarDualCoordinates_involutive] at he
    exact hz (he.trans polarDualCoordinatesLinear.map_zero)
  obtain ⟨hn,hContr⟩ := zorn_second_input_on_eight_support_norm_and_product D
    (zornConjugate x) (polarDualCoordinates z) (zornConjugate_ne_zero hx) (by rwa [zornNorm_conjugate])
    hz' (hX.symm ▸ hxS) (hX.symm ▸ hZ.symm ▸ hSub)
  rw [zornNorm_polarDualCoordinates] at hn
  refine ⟨hn,fun y => ?_⟩
  rw [dot_polarDualCoordinates,zornPolar_symm (polarDualCoordinates z),zorn_polar_adjoint,hContr]
  simp [zornPolar]

theorem zorn_nonzero_output_input_on_eight_support
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (hA : ZornFiveIndependentNoSingularSix d.a) (hB : ZornFiveIndependentNoSingularSix d.b)
    (hC : ZornFiveIndependentNoSingularSix d.c)
    (x z : Vec 8 F) (hx : x ≠ 0) (hx0 : zornNorm x = 0) (hz : z ≠ 0) (hxS : (activeLabels d x).card = 8)
    (hSub : activeVectorLabels d.c z ⊆ activeLabels d x) :
    zornNorm z = 0 ∧ activeVectorLabels d.c z = activeLabels d x ∧ ∀ y, dot z (zorn x y) = 0 := by
  let D := d.toZornTrilinear.swapSecondThird.toCoordinate
  obtain ⟨hDA,hDB,hDC⟩ := zorn_opposing_swap_preserves_circuit_conditions d hA hB hC
  obtain ⟨hX,hZ⟩ := zorn_output_coordinate_supports d x z
  have hz' : polarDualCoordinates z ≠ 0 := fun h => by
    have he := congrArg polarDualCoordinates h
    rw [polarDualCoordinates_involutive] at he
    exact hz (he.trans polarDualCoordinatesLinear.map_zero)
  obtain ⟨hn,hSupp,hContr⟩ := zorn_nonzero_second_input_on_eight_support D hDA hDB hDC
    (zornConjugate x) (polarDualCoordinates z) (zornConjugate_ne_zero hx) (by rwa [zornNorm_conjugate])
    hz' (hX.symm ▸ hxS) (hX.symm ▸ hZ.symm ▸ hSub)
  rw [zornNorm_polarDualCoordinates] at hn
  rw [hX,hZ] at hSupp
  refine ⟨hn,hSupp,fun y => ?_⟩
  rw [dot_polarDualCoordinates,zornPolar_symm (polarDualCoordinates z),zorn_polar_adjoint,hContr]
  simp [zornPolar]

omit [CharP F 2] [IsAlgClosed F] in
private theorem dot_zorn_conjugates (v w : Vec 8 F) : dot (zornConjugate v) (zornConjugate w) = dot v w := by
  simp [dot,zornConjugate,Fin.sum_univ_succ]
  ring

theorem zorn_same_support_second_output_contraction_zero
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (y z : Vec 8 F)
    (hy : y ≠ 0) (hy0 : zornNorm y = 0) (hz : z ≠ 0)
    (hyS : (activeVectorLabels d.b y).card = 8)
    (hSub : activeVectorLabels d.c z ⊆ activeVectorLabels d.b y) : ∀ t, dot z (zorn t y) = 0 := by
  let D := d.toZornTrilinear.swapFirstSecond.toCoordinate
  have hY := zorn_swapFirstSecond_active d y
  have hZ : activeVectorLabels D.c (zornConjugate z) = activeVectorLabels d.c z := by
    ext i
    rw [mem_activeVectorLabels,mem_activeVectorLabels]
    change dot (zornConjugate (d.c i)) (zornConjugate z) ≠ 0 ↔ _
    rw [dot_zorn_conjugates]
  have h := (zorn_output_input_on_eight_support_norm_and_contraction D (zornConjugate y) (zornConjugate z)
    (zornConjugate_ne_zero hy) (by rwa [zornNorm_conjugate]) (zornConjugate_ne_zero hz)
    (hY.symm ▸ hyS) (hY.symm ▸ hZ.symm ▸ hSub)).2
  intro t
  have he := h (zornConjugate t)
  rw [← zorn_conjugate_product,dot_zorn_conjugates] at he
  exact he

theorem zorn_eight_label_common_support_inputs
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (hA : ZornFiveIndependentNoSingularSix d.a) (hB : ZornFiveIndependentNoSingularSix d.b)
    (hC : ZornFiveIndependentNoSingularSix d.c)
    (x : Vec 8 F) (hx : x ≠ 0) (hx0 : zornNorm x = 0) (hxS : (activeLabels d x).card = 8)
    (hBRank : finrank F (labelSpan (F := F) d.b (Finset.univ \ activeLabels d x)) = 7)
    (hCRank : finrank F (labelSpan (F := F) d.c (Finset.univ \ activeLabels d x)) = 7) :
    let S := activeLabels d x
    let P := labelKernel d.a S
    finrank F P = 2 ∧ TotallySingular P ∧ (∀ w ∈ P, zornPolar x w = 0) ∧
      ∃ y z : Vec 8 F, y ≠ 0 ∧ z ≠ 0 ∧ zornNorm y = 0 ∧ zornNorm z = 0 ∧
        activeVectorLabels d.b y = S ∧ activeVectorLabels d.c z = S ∧
        zorn x y = 0 ∧ (∀ v, dot z (zorn x v) = 0) ∧ (∀ w, dot z (zorn w y) = 0) := by
  classical
  dsimp only
  let S := activeLabels d x
  let D := Finset.univ \ S
  let Y := labelKernel d.b D
  let Z := labelKernel d.c D
  have hDimY := labelKernel_finrank d.b D
  change finrank F Y + finrank F (labelSpan (F := F) d.b D) = 8 at hDimY
  have hDimZ := labelKernel_finrank d.c D
  change finrank F Z + finrank F (labelSpan (F := F) d.c D) = 8 at hDimZ
  change finrank F (labelSpan (F := F) d.b D) = 7 at hBRank
  change finrank F (labelSpan (F := F) d.c D) = 7 at hCRank
  obtain ⟨y',hy'⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := F) (M := Y)).mp (by omega)
  obtain ⟨z',hz'⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := F) (M := Z)).mp (by omega)
  let y : Vec 8 F := y'.1
  let z : Vec 8 F := z'.1
  have hy : y ∈ Y := y'.2
  have hz : z ∈ Z := z'.2
  have hyN : y ≠ 0 := fun h => hy' (Subtype.ext h)
  have hzN : z ≠ 0 := fun h => hz' (Subtype.ext h)
  have hYsub : activeVectorLabels d.b y ⊆ S := by
    intro i hi
    by_contra h
    exact (mem_activeVectorLabels _ _ _).mp hi ((mem_labelKernel _ _ _).mp hy i
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h⟩))
  have hZsub : activeVectorLabels d.c z ⊆ S := by
    intro i hi
    by_contra h
    exact (mem_activeVectorLabels _ _ _).mp hi ((mem_labelKernel _ _ _).mp hz i
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h⟩))
  obtain ⟨hy0,hyS,hXY⟩ := zorn_nonzero_second_input_on_eight_support d hA hB hC x y hx hx0 hyN hxS hYsub
  obtain ⟨hz0,hzS,hXZ⟩ := zorn_nonzero_output_input_on_eight_support d hA hB hC x z hx hx0 hzN hxS hZsub
  have hYZ := zorn_same_support_second_output_contraction_zero d y z hyN hy0 hzN (hyS.symm ▸ hxS)
    (hyS.symm ▸ hZsub)
  let P := labelKernel d.a S
  have hPdim : finrank F P = 2 := by
    have hR := (zorn_second_null_eight_label_exact_ranks d hyN hy0 (hyS.symm ▸ hxS)).1
    rw [hyS] at hR
    have hDim := labelKernel_finrank d.a S
    change finrank F P + finrank F (labelSpan (F := F) d.a S) = 8 at hDim
    have hR' : finrank F (labelSpan (F := F) d.a S) = 6 := hR
    rw [hR'] at hDim
    omega
  have hPW (w : Vec 8 F) (hw : w ∈ P) : zorn w y = 0 := by
    apply zorn_product_zero_of_disjoint_supports d
    rw [hyS]
    apply Finset.disjoint_left.mpr
    intro i hi hiS
    exact (mem_activeLabels _ _ _).mp hi ((mem_labelKernel _ _ _).mp hw _ hiS)
  have hPnull : TotallySingular P := fun w hw => zorn_left_input_null_of_zero_product hyN (hPW w hw)
  have hPolar (w : Vec 8 F) (hw : w ∈ P) : zornPolar x w = 0 := by
    have hxy : zorn (x+w) y = 0 := by rw [zorn_add_left,hXY,hPW w hw,zero_add]
    have hNorm := zorn_left_input_null_of_zero_product hyN hxy
    rwa [zornNorm_add,hx0,hPnull w hw,zero_add,zero_add] at hNorm
  exact ⟨hPdim,hPnull,hPolar,y,z,hyN,hzN,hy0,hz0,hyS,hzS,hXY,hXZ,hYZ⟩

end OctonionRank
