import OctonionRank.LowerBound.PairedSliceFactors
import OctonionRank.LowerBound.EightLabelCommonSupport

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

theorem zorn_second_output_range_le_label_span {r : ℕ}
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) r) (y : Vec 8 F) :
    (zornRight y).range ≤ labelSpan (F := F) d.c (activeVectorLabels d.b y) := by
  let e := d.toZornTrilinear.swapFirstSecond.toCoordinate
  let L := zornConjugateLinear (F := F)
  have h := zorn_first_output_range_le e (zornConjugate y)
  rw [outputColumns_range_eq_labelSpan,zorn_swapFirstSecond_active] at h
  have hMap := Submodule.map_mono (f := L) h
  have hOut : (labelSpan (F := F) e.c (activeVectorLabels d.b y)).map L =
      labelSpan (F := F) d.c (activeVectorLabels d.b y) := by
    rw [labelSpan,Submodule.map_span,Set.image_image]
    change Submodule.span F ((fun i => zornConjugate (zornConjugate (d.c i))) '' _) = _
    simp only [zornConjugate_involutive]
    rfl
  rw [hOut] at hMap
  rintro _ ⟨t,rfl⟩
  apply hMap
  refine ⟨zorn (zornConjugate y) (zornConjugate t),⟨zornConjugate t,rfl⟩,?_⟩
  change zornConjugate (zorn (zornConjugate y) (zornConjugate t)) = zorn t y
  rw [zorn_conjugate_product,zornConjugate_involutive,zornConjugate_involutive]

theorem zorn_disjoint_null_support_output_span_bound {r : ℕ}
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) r) {x y : Vec 8 F}
    (hx : x ≠ 0) (hy : y ≠ 0) (hx0 : zornNorm x = 0) (hy0 : zornNorm y = 0)
    (hDis : Disjoint (activeLabels d x) (activeVectorLabels d.b y)) :
    finrank F (labelSpan (F := F) d.c (activeLabels d x ∪ activeVectorLabels d.b y)) + 3 ≤
      finrank F (labelSpan (F := F) d.c (activeLabels d x)) +
      finrank F (labelSpan (F := F) d.c (activeVectorLabels d.b y)) := by
  let A := labelSpan (F := F) d.c (activeLabels d x)
  let B := labelSpan (F := F) d.c (activeVectorLabels d.b y)
  let L := (zornLeft x).range
  let R := (zornRight y).range
  have hL : L ≤ A := by
    change L ≤ labelSpan (F := F) d.c (activeLabels d x)
    rw [← outputColumns_range_eq_labelSpan d]
    exact zorn_first_output_range_le d x
  have hR : R ≤ B := zorn_second_output_range_le_label_span d y
  have hLD : finrank F L = 4 := zornLeft_four_at_null hx hx0
  have hRD : finrank F R = 4 := zornRight_four_at_null hy hy0
  obtain ⟨V,hD,hLeft,hRight⟩ := zorn_disjoint_product_output_space hx hx0
    (zorn_product_zero_of_disjoint_supports d x y hDis)
  have hSum : L ⊔ R ≤ V := by
    apply sup_le
    · rintro _ ⟨z,rfl⟩
      exact hLeft z
    · rintro _ ⟨z,rfl⟩
      exact hRight z
  have h1 := (Submodule.finrank_mono hSum).trans hD
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq L R
  have h3 := Submodule.finrank_mono (inf_le_inf hL hR)
  have h4 := Submodule.finrank_sup_add_finrank_inf_eq A B
  have hEq : labelSpan (F := F) d.c (activeLabels d x ∪ activeVectorLabels d.b y) = A ⊔ B := by
    unfold A B
    rw [labelSpan,labelSpan,labelSpan,Finset.coe_union,Set.image_union,Submodule.span_union]
  rw [hEq]
  change finrank F (A ⊔ B : Submodule F (Vec 8 F)) + 3 ≤ finrank F A + finrank F B
  omega

theorem zorn_product_zero_forces_disjoint_with_independent_first_output_columns {r : ℕ}
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) r) (x y : Vec 8 F)
    (hLI : LinearIndependent F (fun i : activeLabels d x => d.c i.1))
    (hxy : zorn x y = 0) :
    Disjoint (activeLabels d x) (activeVectorLabels d.b y) := by
  have h : (∑ i : activeLabels d x, (dot (d.a i.1) x * dot (d.b i.1) y) • d.c i.1) = 0 := by
    rw [Finset.sum_coe_sort (activeLabels d x) (fun i => (dot (d.a i) x * dot (d.b i) y) • d.c i),
      Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by
      have he : dot (d.a i) x = 0 := by simpa only [mem_activeLabels,not_not] using hi
      rw [he,zero_mul,zero_smul]),← zorn_evaluated_term_sum]
    exact hxy
  apply Finset.disjoint_left.mpr
  intro i hi hj
  exact mul_ne_zero ((mem_activeLabels _ _ _).mp hi) ((mem_activeVectorLabels _ _ _).mp hj)
    (Fintype.linearIndependent_iff.mp hLI _ h ⟨i,hi⟩)

theorem zorn_cycle_preserves_coordinate_contraction
    (x y z : Vec 8 F) :
    dot (zorn (zornOutputCycleInputEquiv z) x) (zornOutputCycleInputEquiv.symm y) =
      dot (zorn x y) z := by
  change dot (zorn (zornConjugate (polarDualCoordinates z)) x) (polarDualCoordinates (zornConjugate y)) =
    dot (zorn x y) z
  rw [← zornPolar_polarDualCoordinates,polarDualCoordinates_involutive,
    ← zorn_trilinear_cycle_output,zornPolar_polarDualCoordinates]

private theorem lower_bound_of_pencil_support_containment [Infinite F] {r : ℕ}
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) r)
    (W : Submodule F (Vec 8 F)) (hW : finrank F W = 2) (U : Finset (Fin r))
    (h : ∀ w ∈ W, activeLabels d w ⊆ U) : 8 ≤ U.card := by
  apply (zorn_two_subspace_support_lower d W hW.ge).trans
  apply Finset.card_le_card
  intro i hi
  obtain ⟨w,hw,he⟩ := (mem_subspaceSupport _ _ _).mp hi
  exact h w hw ((mem_activeLabels _ _ _).mpr he)

variable [CharP F 2] [IsAlgClosed F]

omit [CharP F 2] [IsAlgClosed F] in
theorem zorn_second_six_active_output_rank_five
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    {y : Vec 8 F} (hy : y ≠ 0) (hy0 : zornNorm y = 0) (hS : (activeVectorLabels d.b y).card = 6)
    (hFiveA : ∀ S : Finset (Fin 18), S.card = 5 → finrank F (labelSpan (F := F) d.a S) = 5)
    (hFiveC : ∀ S : Finset (Fin 18), S.card = 5 → finrank F (labelSpan (F := F) d.c S) = 5) :
    finrank F (labelSpan (F := F) d.c (activeVectorLabels d.b y)) = 5 := by
  obtain ⟨U,hSub,hU⟩ := Finset.exists_subset_card_eq (show 5 ≤ (activeVectorLabels d.b y).card by omega)
  have ha := Submodule.finrank_mono (labelSpan_mono (F := F) d.a hSub)
  have hc := Submodule.finrank_mono (labelSpan_mono (F := F) d.c hSub)
  rw [hFiveA U hU] at ha
  rw [hFiveC U hU] at hc
  have h := zorn_second_null_active_rank_le d hy hy0
  rw [hS] at h
  omega

set_option maxHeartbeats 800000 in
theorem zorn_short_six_opposite_supports_intersect
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    {x y : Vec 8 F} (hx : x ≠ 0) (hy : y ≠ 0) (hx0 : zornNorm x = 0) (hy0 : zornNorm y = 0)
    (hxS : (activeLabels d x).card = 4) (hyS : (activeVectorLabels d.b y).card = 6)
    (hFiveA : ∀ S : Finset (Fin 18), S.card = 5 → finrank F (labelSpan (F := F) d.a S) = 5)
    (hFiveC : ∀ S : Finset (Fin 18), S.card = 5 → finrank F (labelSpan (F := F) d.c S) = 5) :
    ¬ Disjoint (activeLabels d x) (activeVectorLabels d.b y) := by
  classical
  intro hDis
  let I := activeLabels d x
  let J := activeVectorLabels d.b y
  let A := I ∪ J
  let K := Finset.univ \ A
  let P := labelKernel d.c A
  let e := d.toZornTrilinear.swapSecondThird.swapFirstSecond.toCoordinate
  let f := zornOutputCycleInputEquiv (F := F)
  let W := P.map f.toLinearMap
  have hI : I.card = 4 := hxS
  have hJ : J.card = 6 := hyS
  have hA : A.card = 10 := by
    change (I ∪ J).card = 10
    rw [Finset.card_union_of_disjoint hDis,hI,hJ]
  have hK : K.card = 8 := by
    change (Finset.univ \ A).card = 8
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,hA]
  have hIRank : finrank F (labelSpan (F := F) d.c I) = 4 := by
    have hl := (firstSlice_rank_le_active d x).1
    rw [firstSlice_zorn_rank_at_null hx hx0,outputColumns_rank] at hl
    have hu := (outputColumns d I).rank_le_card_width
    rw [Fintype.card_coe,hI,outputColumns_rank] at hu
    change 4 ≤ finrank F (labelSpan (F := F) d.c I) at hl
    omega
  have hJRank : finrank F (labelSpan (F := F) d.c J) = 5 :=
    zorn_second_six_active_output_rank_five d hy hy0 hyS hFiveA hFiveC
  have hRank := zorn_disjoint_null_support_output_span_bound d hx hy hx0 hy0 hDis
  change finrank F (labelSpan (F := F) d.c A) + 3 ≤
    finrank F (labelSpan (F := F) d.c I) + finrank F (labelSpan (F := F) d.c J) at hRank
  have hMin := (zorn_opposing_eight_label_ranks d A (by omega)).2
  have hP : finrank F P = 2 := by
    have h := labelKernel_finrank d.c A
    change finrank F P + _ = 8 at h
    omega
  have hW : finrank F W = 2 := (f.finrank_map_eq P).trans hP
  have hW0 : TotallySingular W := by
    rintro _ ⟨z,hz,rfl⟩
    change zornNorm (f z) = 0
    rw [zorn_output_cycle_input_equiv_norm]
    exact active_output_kernel_totallySingular d hx z ((mem_labelKernel _ _ _).mpr
      (fun i hi => (mem_labelKernel _ _ _).mp hz i (Finset.mem_union_left J hi)))
  have hSub (w : Vec 8 F) (hw : w ∈ W) : activeLabels e w ⊆ K := by
    obtain ⟨z,hz,rfl⟩ := hw
    have h := (zorn_cycle_output_to_first_supports d 0 0 z).1
    change activeLabels e (f z) = activeVectorLabels d.c z at h
    change activeLabels e (f z) ⊆ K
    rw [h]
    intro i hi
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun h => (mem_activeVectorLabels _ _ _).mp hi
      ((mem_labelKernel _ _ _).mp hz i h)⟩
  obtain ⟨w,hw,hws⟩ := exists_pencil_input_realizing_support e.a W hW
  have hCover : subspaceSupport e.a W = K := by
    apply Finset.eq_of_subset_of_card_le
    · intro i hi
      obtain ⟨v,hv,he⟩ := (mem_subspaceSupport _ _ _).mp hi
      exact hSub v hv ((mem_activeLabels _ _ _).mpr he)
    · rw [hK]
      exact zorn_two_subspace_support_lower e W hW.ge
  have hwS : activeLabels e w = K := hws.trans hCover
  have hwN : w ≠ 0 := by
    have hi : (activeLabels e w).Nonempty := Finset.card_pos.mp (by rw [hwS,hK]; decide)
    obtain ⟨i,hi⟩ := hi
    intro he
    exact (mem_activeLabels _ _ _).mp hi (by simp [he,dot])
  have hRankC := (zorn_null_eight_label_exact_ranks e w hwN (hW0 w hw) (by rw [hwS,hK])).2
  rw [hwS,outputColumns_rank] at hRankC
  let Q := labelKernel e.c K
  have hQ : finrank F Q = 2 := by
    have h := labelKernel_finrank e.c K
    change finrank F Q + _ = 8 at h
    omega
  have hxK : x ∈ labelKernel e.b K := by
    have h := (zorn_cycle_output_to_first_supports d x 0 0).2.1
    change activeVectorLabels e.b x = I at h
    apply (mem_labelKernel _ _ _).mpr
    intro i hi
    by_contra hn
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_left J
      (h ▸ (mem_activeVectorLabels _ _ _).mpr hn))
  obtain ⟨p,hp,q,hq,hpN,hpq⟩ := zorn_plane_has_independent_vectors W hW
  have hAnn (v : Vec 8 F) (hv : v ∈ Q) : zorn x (f v) = 0 := by
    apply zornPolarForm_nondegenerate.1
    intro z
    change zornPolar (zorn x (f v)) z = 0
    have h := zorn_pencil_opposing_kernels_contract_zero e p q hpN hpq (hW0 p hp) (hW0 q hq)
      (zorn_plane_members_polar_zero hW0 hp hq) K (hSub p hp) (hSub q hq)
      (f (polarDualCoordinates z)) x v hxK hv
    have he := zorn_cycle_preserves_coordinate_contraction x (f v) (polarDualCoordinates z)
    change dot (zorn (f (polarDualCoordinates z)) x) (f.symm (f v)) =
      dot (zorn x (f v)) (polarDualCoordinates z) at he
    rw [LinearEquiv.symm_apply_apply] at he
    have hOut : dot (zorn x (f v)) (polarDualCoordinates z) = zornPolar (zorn x (f v)) z := by
      rw [← zornPolar_polarDualCoordinates,polarDualCoordinates_involutive]
    exact hOut.symm.trans (he.symm.trans h)
  have hLI : LinearIndependent F (fun i : I => d.c i.1) :=
    (linearIndependent_labelSpan_card d.c I).mpr (hI.trans hIRank.symm)
  let conjugate := LinearEquiv.ofInvolutive (zornConjugateLinear (F := F)) zornConjugate_involutive
  let M := Q.map (f.trans conjugate).toLinearMap
  have hM : finrank F M = 2 := ((f.trans conjugate).finrank_map_eq Q).trans hQ
  have hBound := lower_bound_of_pencil_support_containment d.toZornTrilinear.swapFirstSecond.toCoordinate M hM J
  have h8 := hBound (fun w hw => by
    obtain ⟨v,hv,rfl⟩ := hw
    change activeLabels d.toZornTrilinear.swapFirstSecond.toCoordinate (zornConjugate (f v)) ⊆ J
    rw [zorn_swapFirstSecond_active]
    have hSame := (zorn_cycle_output_to_first_supports d 0 (f v) 0).2.2
    change activeVectorLabels e.c (f.symm (f v)) = activeVectorLabels d.b (f v) at hSame
    rw [LinearEquiv.symm_apply_apply] at hSame
    have hDis' := zorn_product_zero_forces_disjoint_with_independent_first_output_columns d x (f v) hLI (hAnn v hv)
    intro i hi
    have hiK : i ∉ K := fun hiK => (mem_activeVectorLabels _ _ _).mp (hSame.symm ▸ hi)
      ((mem_labelKernel _ _ _).mp hv i hiK)
    have hiA : i ∈ A := by
      by_contra hn
      exact hiK (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hn⟩)
    exact (Finset.mem_union.mp hiA).resolve_left (fun he => Finset.disjoint_left.mp hDis' he hi))
  omega

omit [CharP F 2] [IsAlgClosed F] in
private theorem zorn_output_short_candidate_of_small_opposing_union
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    {x y : Vec 8 F} (hx : x ≠ 0)
    (hA : 12 ≤ (activeLabels d x ∪ activeVectorLabels d.b y).card)
    (hR : finrank F (labelSpan (F := F) d.c (activeLabels d x ∪ activeVectorLabels d.b y)) ≤ 7) :
    ∃ z : Vec 8 F, z ≠ 0 ∧ zornNorm z = 0 ∧
      (activeVectorLabels d.c z) ⊆ Finset.univ \ (activeLabels d x ∪ activeVectorLabels d.b y) ∧
      4 ≤ (activeVectorLabels d.c z).card ∧ (activeVectorLabels d.c z).card ≤ 6 := by
  let A := activeLabels d x ∪ activeVectorLabels d.b y
  let W := labelKernel d.c A
  have hD := labelKernel_finrank d.c A
  change finrank F W + _ = 8 at hD
  have hPos : 0 < finrank F W := by
    change finrank F (labelSpan (F := F) d.c A) ≤ 7 at hR
    omega
  obtain ⟨z,hz⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := F) (M := W)).mp hPos
  have hzN : z.1 ≠ 0 := fun h => hz (Subtype.ext h)
  have hz0 := active_output_kernel_totallySingular d hx z.1
    ((mem_labelKernel _ _ _).mpr (fun i hi => (mem_labelKernel _ _ _).mp z.2 i (Finset.mem_union_left _ hi)))
  have hSub : activeVectorLabels d.c z.1 ⊆ Finset.univ \ A := fun i hi =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun he =>
      (mem_activeVectorLabels _ _ _).mp hi ((mem_labelKernel _ _ _).mp z.2 i he)⟩
  have hCard := Finset.card_le_card hSub
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin] at hCard
  have h4 := zorn_nonzero_first_active_card_lower d.toZornTrilinear.swapSecondThird.swapFirstSecond.toCoordinate
    (x := zornOutputCycleInputEquiv z.1)
    (fun h => hzN (zornOutputCycleInputEquiv.injective (h.trans zornOutputCycleInputEquiv.map_zero.symm)))
  change 4 ≤ (activeLabels d.toZornTrilinear.swapSecondThird.swapFirstSecond.toCoordinate
    (zornOutputCycleInputEquiv z.1)).card at h4
  have he := (zorn_cycle_output_to_first_supports d 0 0 z.1).1
  change activeLabels d.toZornTrilinear.swapSecondThird.swapFirstSecond.toCoordinate
    (zornOutputCycleInputEquiv z.1) = activeVectorLabels d.c z.1 at he
  rw [he] at h4
  change 12 ≤ A.card at hA
  exact ⟨z.1,hzN,hz0,hSub,h4,by omega⟩

omit [CharP F 2] [IsAlgClosed F] in
theorem zorn_coordinate_output_swap_preserves_five_wise
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (hFiveA : ∀ S : Finset (Fin 18), S.card = 5 → finrank F (labelSpan (F := F) d.a S) = 5)
    (hFiveB : ∀ S : Finset (Fin 18), S.card = 5 → finrank F (labelSpan (F := F) d.b S) = 5)
    (hFiveC : ∀ S : Finset (Fin 18), S.card = 5 → finrank F (labelSpan (F := F) d.c S) = 5) :
    let e := d.toZornTrilinear.swapSecondThird.toCoordinate
    (∀ S : Finset (Fin 18), S.card = 5 → finrank F (labelSpan (F := F) e.a S) = 5) ∧
    (∀ S : Finset (Fin 18), S.card = 5 → finrank F (labelSpan (F := F) e.b S) = 5) ∧
    (∀ S : Finset (Fin 18), S.card = 5 → finrank F (labelSpan (F := F) e.c S) = 5) := by
  let p := LinearEquiv.ofInvolutive (polarDualCoordinatesLinear (F := F)) polarDualCoordinates_involutive
  let c := LinearEquiv.ofInvolutive (zornConjugateLinear (F := F)) zornConjugate_involutive
  let f := p.trans (c.trans p)
  exact ⟨fun S hS => (finrank_labelSpan_unchanged_of_injective d.a S f.toLinearMap f.injective).trans (hFiveA S hS),
    fun S hS => (finrank_labelSpan_unchanged_of_injective d.c S p.toLinearMap p.injective).trans (hFiveC S hS),
    fun S hS => (finrank_labelSpan_unchanged_of_injective d.b S p.toLinearMap p.injective).trans (hFiveB S hS)⟩

omit [CharP F 2] [IsAlgClosed F] in
theorem zorn_input_swap_preserves_opposing_five_wise
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (hFiveA : ∀ S : Finset (Fin 18), S.card = 5 → finrank F (labelSpan (F := F) d.a S) = 5)
    (hFiveC : ∀ S : Finset (Fin 18), S.card = 5 → finrank F (labelSpan (F := F) d.c S) = 5) :
    let g := d.toZornTrilinear.swapFirstSecond.toCoordinate
    (∀ S : Finset (Fin 18), S.card = 5 → finrank F (labelSpan (F := F) g.b S) = 5) ∧
    (∀ S : Finset (Fin 18), S.card = 5 → finrank F (labelSpan (F := F) g.c S) = 5) := by
  let p := LinearEquiv.ofInvolutive (polarDualCoordinatesLinear (F := F)) polarDualCoordinates_involutive
  let c := LinearEquiv.ofInvolutive (zornConjugateLinear (F := F)) zornConjugate_involutive
  let f := p.trans (c.trans p)
  exact ⟨fun S hS => (finrank_labelSpan_unchanged_of_injective d.a S f.toLinearMap f.injective).trans (hFiveA S hS),
    fun S hS => (finrank_labelSpan_unchanged_of_injective d.c S c.toLinearMap c.injective).trans (hFiveC S hS)⟩

omit [CharP F 2] [IsAlgClosed F] in
theorem zorn_second_null_five_active_impossible_of_five_wise
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (hFiveA : ∀ S : Finset (Fin 18), S.card = 5 → finrank F (labelSpan (F := F) d.a S) = 5)
    (hFiveC : ∀ S : Finset (Fin 18), S.card = 5 → finrank F (labelSpan (F := F) d.c S) = 5)
    (y : Vec 8 F) (hy : y ≠ 0) (hy0 : zornNorm y = 0) : (activeVectorLabels d.b y).card ≠ 5 := by
  let g := d.toZornTrilinear.swapFirstSecond.toCoordinate
  obtain ⟨hGB,hGC⟩ := zorn_input_swap_preserves_opposing_five_wise d hFiveA hFiveC
  have h := zorn_null_five_active_impossible_of_five_independent g hGB hGC (zornConjugate y)
    (zornConjugate_ne_zero hy) ((zornNorm_conjugate y).trans hy0)
  rwa [zorn_swapFirstSecond_active] at h

set_option maxHeartbeats 700000 in
theorem zorn_short_eight_opposite_supports_intersect_of_five_wise
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    {x y : Vec 8 F} (hx : x ≠ 0) (hy : y ≠ 0) (hx0 : zornNorm x = 0) (hy0 : zornNorm y = 0)
    (hxS : (activeLabels d x).card = 4) (hyS : (activeVectorLabels d.b y).card = 8)
    (hFiveA : ∀ S : Finset (Fin 18), S.card = 5 → finrank F (labelSpan (F := F) d.a S) = 5)
    (hFiveB : ∀ S : Finset (Fin 18), S.card = 5 → finrank F (labelSpan (F := F) d.b S) = 5)
    (hFiveC : ∀ S : Finset (Fin 18), S.card = 5 → finrank F (labelSpan (F := F) d.c S) = 5) :
    ¬ Disjoint (activeLabels d x) (activeVectorLabels d.b y) := by
  classical
  intro hDis
  have hUnion : 12 ≤ (activeLabels d x ∪ activeVectorLabels d.b y).card := by
    rw [Finset.card_union_of_disjoint hDis,hxS,hyS]
  have hI := (outputColumns d (activeLabels d x)).rank_le_card_width
  rw [Fintype.card_coe,hxS,outputColumns_rank] at hI
  have hJ := (zorn_second_null_eight_label_exact_ranks d hy hy0 hyS).2
  have hR := zorn_disjoint_null_support_output_span_bound d hx hy hx0 hy0 hDis
  obtain ⟨z,hz,hz0,hzSub,hz4,hz6⟩ := zorn_output_short_candidate_of_small_opposing_union d hx
    hUnion (by omega)
  let e := d.toZornTrilinear.swapSecondThird.toCoordinate
  let x' := zornConjugate x
  let z' := polarDualCoordinates z
  have hx' : x' ≠ 0 := zornConjugate_ne_zero hx
  have hx'0 : zornNorm x' = 0 := (zornNorm_conjugate x).trans hx0
  have hz' : z' ≠ 0 := fun h => hz ((Function.LeftInverse.injective polarDualCoordinates_involutive)
    (h.trans (polarDualCoordinatesLinear (F := F)).map_zero.symm))
  have hz'0 : zornNorm z' = 0 := (zornNorm_polarDualCoordinates z).trans hz0
  have hxe : activeLabels e x' = activeLabels d x := (zorn_output_coordinate_supports d x z).1
  have hze : activeVectorLabels e.b z' = activeVectorLabels d.c z := (zorn_output_coordinate_supports d x z).2
  have hDis' : Disjoint (activeLabels e x') (activeVectorLabels e.b z') := by
    rw [hxe,hze]
    exact Finset.disjoint_left.mpr (fun i hi h => (Finset.mem_sdiff.mp (hzSub h)).2 (Finset.mem_union_left _ hi))
  obtain ⟨hEFA,_,hEFC⟩ := zorn_coordinate_output_swap_preserves_five_wise d hFiveA hFiveB hFiveC
  have hNo5 := zorn_second_null_five_active_impossible_of_five_wise e hEFA hEFC z' hz' hz'0
  rw [hze] at hNo5
  by_cases h4 : (activeVectorLabels d.c z).card = 4
  · exact zorn_opposite_short_supports_intersect e hx' hz' hx'0 hz'0 (hxe.symm ▸ hxS) (hze.symm ▸ h4) hDis'
  · have h6 : (activeVectorLabels d.c z).card = 6 := by omega
    exact zorn_short_six_opposite_supports_intersect e hx' hz' hx'0 hz'0 (hxe.symm ▸ hxS)
      (hze.symm ▸ h6) hEFA hEFC hDis'

theorem zorn_two_disjoint_opposite_sixes_force_third
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    {x y : Vec 8 F} (hx : x ≠ 0) (hy : y ≠ 0) (hx0 : zornNorm x = 0) (hy0 : zornNorm y = 0)
    (hxS : (activeLabels d x).card = 6) (hyS : (activeVectorLabels d.b y).card = 6)
    (hFiveA : ∀ S : Finset (Fin 18), S.card = 5 → finrank F (labelSpan (F := F) d.a S) = 5)
    (hFiveB : ∀ S : Finset (Fin 18), S.card = 5 → finrank F (labelSpan (F := F) d.b S) = 5)
    (hFiveC : ∀ S : Finset (Fin 18), S.card = 5 → finrank F (labelSpan (F := F) d.c S) = 5)
    (hDis : Disjoint (activeLabels d x) (activeVectorLabels d.b y)) :
    ∃ z : Vec 8 F, z ≠ 0 ∧ zornNorm z = 0 ∧ (activeVectorLabels d.c z).card = 6 ∧
      activeVectorLabels d.c z = Finset.univ \ (activeLabels d x ∪ activeVectorLabels d.b y) := by
  have hUnion : (activeLabels d x ∪ activeVectorLabels d.b y).card = 12 := by
    rw [Finset.card_union_of_disjoint hDis,hxS,hyS]
  have hX := ((zorn_six_active_null_gives_opposing_singular_circuits d hFiveB hFiveC x hx hx0 hxS).2.1).2.1
  have hY := zorn_second_six_active_output_rank_five d hy hy0 hyS hFiveA hFiveC
  have hRank := zorn_disjoint_null_support_output_span_bound d hx hy hx0 hy0 hDis
  obtain ⟨z,hz,hz0,hzSub,hz4,hz6⟩ := zorn_output_short_candidate_of_small_opposing_union d hx
    hUnion.ge (by omega)
  let e := d.toZornTrilinear.swapSecondThird.swapFirstSecond.toCoordinate
  let f := zornOutputCycleInputEquiv (F := F)
  have hz' : f z ≠ 0 := fun h => hz (f.injective (h.trans f.map_zero.symm))
  have hz'0 : zornNorm (f z) = 0 := (zorn_output_cycle_input_equiv_norm z).trans hz0
  have hza : activeLabels e (f z) = activeVectorLabels d.c z := (zorn_cycle_output_to_first_supports d x y z).1
  have hxb : activeVectorLabels e.b x = activeLabels d x := (zorn_cycle_output_to_first_supports d x y z).2.1
  have hb : e.b = d.a := by
    funext i
    change polarDualCoordinates (zornConjugate (zornConjugate (polarDualCoordinates (d.a i)))) = d.a i
    rw [zornConjugate_involutive,polarDualCoordinates_involutive]
  have ha (S : Finset (Fin 18)) (hS : S.card = 5) : finrank F (labelSpan (F := F) e.a S) = 5 :=
    (finrank_labelSpan_unchanged_of_injective d.c S f.symm.toLinearMap f.symm.injective).trans (hFiveC S hS)
  have hc (S : Finset (Fin 18)) (hS : S.card = 5) : finrank F (labelSpan (F := F) e.c S) = 5 :=
    (finrank_labelSpan_unchanged_of_injective d.b S f.toLinearMap f.injective).trans (hFiveB S hS)
  have hNo5 := zorn_null_five_active_impossible_of_five_independent e (hb.symm ▸ hFiveA) hc (f z) hz' hz'0
  rw [hza] at hNo5
  have hNo4 : (activeVectorLabels d.c z).card ≠ 4 := by
    intro h4
    apply zorn_short_six_opposite_supports_intersect e hz' hx hz'0 hx0 (hza.symm ▸ h4) (hxb.symm ▸ hxS) ha hc
    rw [hza,hxb]
    exact Finset.disjoint_left.mpr (fun i hi hj => (Finset.mem_sdiff.mp (hzSub hi)).2 (Finset.mem_union_left _ hj))
  have hS : (activeVectorLabels d.c z).card = 6 := by omega
  refine ⟨z,hz,hz0,hS,Finset.eq_of_subset_of_card_le hzSub ?_⟩
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,hUnion,hS]

end OctonionRank
