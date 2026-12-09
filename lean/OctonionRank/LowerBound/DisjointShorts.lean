import OctonionRank.LowerBound.EightLabelSlices

namespace OctonionRank

open Module

variable {F : Type*} [Field F] {r : ℕ}

theorem zorn_first_output_range_le
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) r) (x : Vec 8 F) :
    (zornLeft x).range ≤ (outputColumns d (activeLabels d x)).mulVecLin.range := by
  rw [← firstSlice_zorn_mulVecLin, firstSlice_factorization d x, Matrix.mul_assoc,
    Matrix.mulVecLin_mul]
  exact LinearMap.range_comp_le_range _ _

theorem zorn_nonzero_first_active_card_lower
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) r) {x : Vec 8 F} (hx : x ≠ 0) :
    4 ≤ (activeLabels d x).card := by
  have hs := (firstSlice_rank_le_active d x).1
  have hc := (outputColumns d (activeLabels d x)).rank_le_card_width
  rw [Fintype.card_coe] at hc
  by_cases hq : zornNorm x = 0
  · rw [firstSlice_zorn_rank_at_null hx hq] at hs
    omega
  · rw [firstSlice_zorn_rank_at_regular hq] at hs
    omega

theorem outputColumns_range_eq_labelSpan {m n k : ℕ} {T : Tensor m n k F}
    (d : Decomposition T r) (S : Finset (Fin r)) :
    (outputColumns d S).mulVecLin.range = labelSpan (F := F) d.c S := by
  rw [Matrix.range_mulVecLin, labelSpan]
  congr 1
  ext z
  exact ⟨fun ⟨i, hi⟩ => ⟨i.1, i.2, hi⟩, fun ⟨i, hi, hz⟩ => ⟨⟨i, hi⟩, hz⟩⟩

theorem zorn_first_short_outputs_in_range
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) r)
    {x : Vec 8 F} (hx : x ≠ 0) (hxq : zornNorm x = 0) (hS : (activeLabels d x).card = 4)
    (i : Fin r) (hi : i ∈ activeLabels d x) :
    ∃ y, zorn x y = d.c i := by
  let C := outputColumns d (activeLabels d x)
  let M := firstSlice zornTensor x
  have hR : M.mulVecLin.range ≤ C.mulVecLin.range := by
    rw [show M.mulVecLin = zornLeft x from firstSlice_zorn_mulVecLin x]
    exact zorn_first_output_range_le d x
  have hM : finrank F M.mulVecLin.range = 4 := firstSlice_zorn_rank_at_null hx hxq
  have hC : finrank F C.mulVecLin.range ≤ 4 := by
    have hh := C.rank_le_card_width
    rwa [Fintype.card_coe, hS] at hh
  have he : M.mulVecLin.range = C.mulVecLin.range :=
    Submodule.eq_of_le_of_finrank_le hR (hM.symm ▸ hC)
  have hmem : d.c i ∈ C.mulVecLin.range := by
    exact ⟨Pi.single ⟨i, hi⟩ 1, Matrix.mulVec_single_one C ⟨i, hi⟩⟩
  rw [← he, show M.mulVecLin = zornLeft x from firstSlice_zorn_mulVecLin x] at hmem
  obtain ⟨y, hy⟩ := hmem
  exact ⟨y, hy⟩

theorem zorn_second_short_outputs_in_range
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) r)
    {y : Vec 8 F} (hy : y ≠ 0) (hyq : zornNorm y = 0)
    (hS : (activeVectorLabels d.b y).card = 4)
    (i : Fin r) (hi : i ∈ activeVectorLabels d.b y) :
    ∃ x, zorn x y = d.c i := by
  let e := d.toZornTrilinear.swapFirstSecond.toCoordinate
  have hLabels : activeLabels e (zornConjugate y) = activeVectorLabels d.b y :=
    zorn_swapFirstSecond_active d y
  have hyc := zornConjugate_ne_zero hy
  obtain ⟨t, ht⟩ := zorn_first_short_outputs_in_range e hyc (by rwa [zornNorm_conjugate])
    (by rwa [hLabels]) i (by rwa [hLabels])
  have h := congrArg zornConjugate ht
  change zornConjugate (zorn (zornConjugate y) t) = zornConjugate (zornConjugate (d.c i)) at h
  rw [zorn_conjugate_product, zornConjugate_involutive, zornConjugate_involutive] at h
  exact ⟨zornConjugate t, h⟩

theorem zorn_disjoint_product_output_space
    {x y : Vec 8 F} (hx : x ≠ 0) (hxq : zornNorm x = 0) (hxy : zorn x y = 0) :
    ∃ V : Submodule F (Vec 8 F), finrank F V ≤ 5 ∧
      (∀ z, zorn x z ∈ V) ∧ (∀ z, zorn z y ∈ V) := by
  classical
  let e : Vec 8 F := Pi.single 0 1
  have he : e ≠ 0 := by
    intro h
    have hh := congrFun h 0
    simp [e] at hh
  have heq : zornNorm e = 0 := by simp [e, zornNorm]
  obtain ⟨g, hg⟩ := zorn_autotopy_maps_null he hx heq hxq
  let v := g.second.symm y
  have hv : g.second v = y := g.second.apply_symm_apply y
  have hvZero : zorn e v = 0 := by
    apply g.output.injective
    rw [← g.law, hg, hv, hxy, map_zero]
  have hvTop : v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 ∧ v 3 = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [e, zorn, Pi.single_apply] using congrFun hvZero 0
    · simpa [e, zorn, Pi.single_apply] using congrFun hvZero 1
    · simpa [e, zorn, Pi.single_apply] using congrFun hvZero 2
    · simpa [e, zorn, Pi.single_apply] using congrFun hvZero 3
  let A : Matrix (Fin 8) (Fin 5) F := fun i j =>
    ![(Pi.single 0 1 : Vec 8 F) i, (Pi.single 1 1 : Vec 8 F) i,
      (Pi.single 2 1 : Vec 8 F) i, (Pi.single 3 1 : Vec 8 F) i, v i] j
  let U := A.mulVecLin.range
  have hDimU : finrank F U ≤ 5 := by simpa [U, Matrix.rank] using A.rank_le_card_width
  have hA (z : Vec 5 F) :
      A.mulVec z = ![z 0, z 1, z 2, z 3, 0, 0, 0, 0] + z 4 • v := by
    funext i
    fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Pi.single_apply] <;> ring
  have hLeft (z : Vec 8 F) : zorn e z ∈ U := by
    refine ⟨![z 0, z 1, z 2, z 3, 0], ?_⟩
    rw [Matrix.mulVecLin_apply, hA]
    funext i
    fin_cases i <;> simp [e, zorn]
  have hRight (z : Vec 8 F) : zorn z v ∈ U := by
    let w := zorn z v
    refine ⟨![w 0, w 1, w 2, w 3, z 7], ?_⟩
    rw [Matrix.mulVecLin_apply, hA]
    rcases hvTop with ⟨hv0, hv1, hv2, hv3⟩
    funext i
    fin_cases i <;> simp [w, hv0, hv1, hv2, hv3, zorn]
  let V := U.map g.output.toLinearMap
  have hDimV : finrank F V ≤ 5 :=
    (Submodule.equivMapOfInjective g.output.toLinearMap g.output.injective U).finrank_eq.symm.le.trans hDimU
  refine ⟨V, hDimV, ?_, ?_⟩
  · intro z
    let t := g.second.symm z
    refine ⟨zorn e t, hLeft t, ?_⟩
    change g.output (zorn e t) = _
    rw [← g.law, hg, g.second.apply_symm_apply]
  · intro z
    let t := g.first.symm z
    refine ⟨zorn t v, hRight t, ?_⟩
    change g.output (zorn t v) = _
    rw [← g.law, g.first.apply_symm_apply, hv]

theorem zorn_opposite_short_supports_intersect [CharP F 2] [IsAlgClosed F]
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    {x y : Vec 8 F} (hx : x ≠ 0) (hy : y ≠ 0) (hxq : zornNorm x = 0) (hyq : zornNorm y = 0)
    (hS : (activeLabels d x).card = 4) (hD : (activeVectorLabels d.b y).card = 4) :
    ¬ Disjoint (activeLabels d x) (activeVectorLabels d.b y) := by
  classical
  intro hDis
  have hxy : zorn x y = 0 := by
    rw [← eval_zornTensor, d.eval_eq]
    funext o
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i ∈ activeLabels d x
    · have hn := Finset.disjoint_left.mp hDis hi
      have hz : dot (d.b i) y = 0 := by simpa only [mem_activeVectorLabels, not_not] using hn
      rw [hz, mul_zero, zero_mul]
    · have hz : dot (d.a i) x = 0 := by simpa only [mem_activeLabels, not_not] using hi
      rw [hz, zero_mul, zero_mul]
  obtain ⟨V, hV, hLeft, hRight⟩ := zorn_disjoint_product_output_space hx hxq hxy
  let A := activeLabels d x ∪ activeVectorLabels d.b y
  have hA : A.card = 8 := by
    dsimp only [A]
    rw [Finset.card_union_of_disjoint hDis, hS, hD]
  have hSpan : labelSpan (F := F) d.c A ≤ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    rcases Finset.mem_union.mp hi with hi | hi
    · obtain ⟨t, ht⟩ := zorn_first_short_outputs_in_range d hx hxq hS i hi
      exact ht ▸ hLeft t
    · obtain ⟨t, ht⟩ := zorn_second_short_outputs_in_range d hy hyq hD i hi
      exact ht ▸ hRight t
  have hl := (zorn_opposing_eight_label_ranks d A (by omega)).2
  have hu := Submodule.finrank_mono hSpan
  omega

theorem zorn_output_coordinate_supports {r : ℕ}
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) r) (x z : Vec 8 F) :
    let e := d.toZornTrilinear.swapSecondThird.toCoordinate
    activeLabels e (zornConjugate x) = activeLabels d x ∧
      activeVectorLabels e.b (polarDualCoordinates z) = activeVectorLabels d.c z := by
  constructor
  · ext i
    rw [mem_activeLabels, mem_activeLabels]
    change dot (polarDualCoordinates (zornConjugate (polarDualCoordinates (d.a i))))
      (zornConjugate x) ≠ 0 ↔ dot (d.a i) x ≠ 0
    rw [← zornPolar_eq_dot_polarDual, zornPolar_conjugate, ← dot_polarDualCoordinates]
  · ext i
    rw [mem_activeVectorLabels, mem_activeVectorLabels]
    change dot (polarDualCoordinates (d.c i)) (polarDualCoordinates z) ≠ 0 ↔ _
    rw [← zornPolar_eq_dot_polarDual, zornPolar_polarDualCoordinates]

theorem zorn_short_disjoint_output_rank_ge_seven_of_no_five_six [CharP F 2] [IsAlgClosed F]
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    {x y : Vec 8 F} (hx : x ≠ 0) (hy : y ≠ 0) (hxq : zornNorm x = 0) (hyq : zornNorm y = 0)
    (hS : (activeLabels d x).card = 4) (hD : 8 ≤ (activeVectorLabels d.b y).card)
    (hNo : ∀ z : Vec 8 F, z ≠ 0 → zornNorm z = 0 →
      (activeVectorLabels d.c z).card ≠ 5 ∧ (activeVectorLabels d.c z).card ≠ 6)
    (hDis : Disjoint (activeLabels d x) (activeVectorLabels d.b y)) :
    7 ≤ finrank F (labelSpan (F := F) d.c (activeVectorLabels d.b y)) := by
  classical
  by_contra! hLow
  let S := activeLabels d x
  let D := activeVectorLabels d.b y
  let A := S ∪ D
  have hxy : zorn x y = 0 := by
    rw [← eval_zornTensor, d.eval_eq]
    funext o
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i ∈ S
    · have hn := Finset.disjoint_left.mp hDis hi
      have hz : dot (d.b i) y = 0 := by simpa only [mem_activeVectorLabels, not_not] using hn
      rw [hz, mul_zero, zero_mul]
    · change i ∉ activeLabels d x at hi
      have hz : dot (d.a i) x = 0 := by simpa only [mem_activeLabels, not_not] using hi
      rw [hz, zero_mul, zero_mul]
  obtain ⟨V, hV, hLeft, hRight⟩ := zorn_disjoint_product_output_space hx hxq hxy
  let I := (zornLeft x).range
  let L : Vec 8 F →ₗ[F] Vec 8 F := zornConjugateLinear
  let R := ((zornLeft (zornConjugate y)).range).map L
  let J := labelSpan (F := F) d.c D
  have hI : finrank F I = 4 := zornLeft_four_at_null hx hxq
  have hR₀ := zornLeft_four_at_null (zornConjugate_ne_zero hy)
    (show zornNorm (zornConjugate y) = 0 by rwa [zornNorm_conjugate])
  have hR : finrank F R = 4 := by
    have hL : Function.Injective L := Function.LeftInverse.injective zornConjugate_involutive
    exact (Submodule.equivMapOfInjective L hL _).finrank_eq.symm.trans hR₀
  have hJ : finrank F J ≤ 6 := Nat.le_of_lt_succ hLow
  have hIso (t : Vec 8 F) : L (zorn (zornConjugate y) t) = zorn (zornConjugate t) y := by
    change zornConjugate _ = _
    rw [zorn_conjugate_product, zornConjugate_involutive]
  have hIR : I ⊔ R ≤ V := by
    apply sup_le
    · rintro _ ⟨t, rfl⟩
      exact hLeft t
    · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
      change L (zorn (zornConjugate y) t) ∈ V
      rw [hIso]
      exact hRight _
  have hRJ : R ≤ J := by
    let e := d.toZornTrilinear.swapFirstSecond.toCoordinate
    have h := zorn_first_output_range_le e (zornConjugate y)
    rw [outputColumns_range_eq_labelSpan, zorn_swapFirstSecond_active] at h
    have hMap := Submodule.map_mono (f := L) h
    apply hMap.trans_eq
    change (labelSpan (F := F) (fun i => zornConjugate (d.c i)) D).map L = J
    rw [labelSpan, Submodule.map_span, Set.image_image]
    change Submodule.span F ((fun i => zornConjugate (zornConjugate (d.c i))) '' (D : Set (Fin 18))) = _
    simp only [zornConjugate_involutive]
    rfl
  have hIntersection : 3 ≤ finrank F ↥(I ⊓ J) := by
    have hDim := Submodule.finrank_sup_add_finrank_inf_eq I R
    have hCap := (Submodule.finrank_mono hIR).trans hV
    have hComp := Submodule.finrank_mono (inf_le_inf_left I hRJ)
    omega
  have hIJ : finrank F ↥(I ⊔ J) ≤ 7 := by
    have hDim := Submodule.finrank_sup_add_finrank_inf_eq I J
    omega
  have hSpan : labelSpan (F := F) d.c A ≤ I ⊔ J := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    rcases Finset.mem_union.mp hi with hi | hi
    · obtain ⟨t, ht⟩ := zorn_first_short_outputs_in_range d hx hxq hS i hi
      exact (show I ≤ I ⊔ J from le_sup_left) (show d.c i ∈ I from ⟨t, ht⟩)
    · exact (show J ≤ I ⊔ J from le_sup_right)
        (show d.c i ∈ J from Submodule.subset_span ⟨i, hi, rfl⟩)
  have hKerDim := labelKernel_finrank d.c A
  have hARank := (Submodule.finrank_mono hSpan).trans hIJ
  have hNe : labelKernel d.c A ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hKerDim
    omega
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hNe
  have hzQ : zornNorm z = 0 := by
    apply zornNorm_eq_zero_of_output_annihilation hy
    intro t
    have he : dot (eval zornTensor t y) z = 0 := by
      rw [d.eval_eq]
      change (∑ o, (∑ i, dot (d.a i) t * dot (d.b i) y * d.c i o) * z o) = 0
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro i _
      simp only [mul_assoc, ← Finset.mul_sum]
      change dot (d.a i) t * (dot (d.b i) y * dot (d.c i) z) = 0
      by_cases hi : i ∈ D
      · have hz' := (mem_labelKernel _ _ _).mp hz i (Finset.mem_union.mpr (Or.inr hi))
        rw [hz', mul_zero, mul_zero]
      · change i ∉ activeVectorLabels d.b y at hi
        have hy' : dot (d.b i) y = 0 := by simpa only [mem_activeVectorLabels, not_not] using hi
        rw [hy', zero_mul, mul_zero]
    simpa only [eval_zornTensor] using he
  let P := activeVectorLabels d.c z
  have hSub : P ⊆ Finset.univ \ A := by
    intro i hi
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h =>
      (mem_activeVectorLabels _ _ _).mp hi ((mem_labelKernel _ _ _).mp hz i h)⟩
  have hPBound := Finset.card_le_card hSub
  have h12 : 12 ≤ A.card := by
    change 12 ≤ (S ∪ D).card
    rw [Finset.card_union_of_disjoint hDis]
    exact Nat.add_le_add hS.ge hD
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin] at hPBound
  have hP6 : P.card ≤ 6 := by omega
  let e := d.toZornTrilinear.swapSecondThird.toCoordinate
  let z' := polarDualCoordinates z
  have hz' : z' ≠ 0 := by
    intro he
    apply hz0
    apply Function.LeftInverse.injective polarDualCoordinates_involutive
    rw [show polarDualCoordinates z = 0 from he]
    exact (map_zero (polarDualCoordinatesLinear (F := F))).symm
  have hz'q : zornNorm z' = 0 := by
    change zornNorm (polarDualCoordinates z) = 0
    rwa [zornNorm_polarDualCoordinates]
  obtain ⟨hLabelsX, hLabelsZ⟩ := zorn_output_coordinate_supports d x z
  change activeLabels e (zornConjugate x) = S at hLabelsX
  change activeVectorLabels e.b z' = P at hLabelsZ
  have hP4 : 4 ≤ P.card := by
    have he := zorn_nonzero_first_active_card_lower e.toZornTrilinear.swapFirstSecond.toCoordinate
      (zornConjugate_ne_zero hz')
    rwa [zorn_swapFirstSecond_active, hLabelsZ] at he
  obtain ⟨h5, h6⟩ := hNo z hz0 hzQ
  have hP : P.card = 4 := by
    change P.card ≠ 5 at h5
    change P.card ≠ 6 at h6
    omega
  apply zorn_opposite_short_supports_intersect e (zornConjugate_ne_zero hx) hz'
    (by rwa [zornNorm_conjugate]) hz'q (hLabelsX.symm ▸ hS) (hLabelsZ.symm ▸ hP)
  rw [hLabelsX, hLabelsZ]
  exact Finset.disjoint_left.mpr (fun i hi hp =>
    (Finset.mem_sdiff.mp (hSub hp)).2 (Finset.mem_union.mpr (Or.inl hi)))

theorem zorn_short_eight_supports_intersect_of_no_five_six [CharP F 2] [IsAlgClosed F]
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    {x y : Vec 8 F} (hx : x ≠ 0) (hy : y ≠ 0) (hxq : zornNorm x = 0) (hyq : zornNorm y = 0)
    (hS : (activeLabels d x).card = 4) (hD : (activeVectorLabels d.b y).card = 8)
    (hNo : ∀ z : Vec 8 F, z ≠ 0 → zornNorm z = 0 →
      (activeVectorLabels d.c z).card ≠ 5 ∧ (activeVectorLabels d.c z).card ≠ 6) :
    ¬ Disjoint (activeLabels d x) (activeVectorLabels d.b y) := by
  intro hDis
  have h7 := zorn_short_disjoint_output_rank_ge_seven_of_no_five_six d hx hy hxq hyq hS hD.ge hNo hDis
  have h6 := (zorn_second_null_eight_label_exact_ranks d hy hyq hD).2
  omega

theorem zorn_second_kernel_min_activity [CharP F 2] [IsAlgClosed F]
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    {x : Vec 8 F} (hx : x ≠ 0) (hxq : zornNorm x = 0) (hX : (activeLabels d x).card = 8)
    (hNoSecond : ∀ y : Vec 8 F, y ≠ 0 → zornNorm y = 0 →
      (activeVectorLabels d.b y).card ≠ 5 ∧ (activeVectorLabels d.b y).card ≠ 6 ∧
        (activeVectorLabels d.b y).card ≠ 7)
    (hNoThird : ∀ z : Vec 8 F, z ≠ 0 → zornNorm z = 0 →
      (activeVectorLabels d.c z).card ≠ 5 ∧ (activeVectorLabels d.c z).card ≠ 6)
    {y : Vec 8 F} (hy : y ∈ labelKernel d.b (activeLabels d x)) (hy0 : y ≠ 0) :
    8 ≤ (activeVectorLabels d.b y).card := by
  let e := d.toZornTrilinear.swapFirstSecond.toCoordinate
  have hyq := active_second_kernel_totallySingular d hx y hy
  have hDis := second_support_disjoint d x y hy
  have hYs : activeLabels e (zornConjugate y) = activeVectorLabels d.b y :=
    zorn_swapFirstSecond_active d y
  have hXs : activeVectorLabels e.b (zornConjugate x) = activeLabels d x := by
    ext j
    rw [mem_activeVectorLabels, mem_activeLabels]
    change dot (polarDualCoordinates (zornConjugate (polarDualCoordinates (d.a j))))
      (zornConjugate x) ≠ 0 ↔ dot (d.a j) x ≠ 0
    rw [← zornPolar_eq_dot_polarDual, zornPolar_conjugate, ← dot_polarDualCoordinates]
  have hZs (z : Vec 8 F) : activeVectorLabels e.c z = activeVectorLabels d.c (zornConjugate z) := by
    ext j
    rw [mem_activeVectorLabels, mem_activeVectorLabels]
    change dot (zornConjugate (d.c j)) z ≠ 0 ↔ dot (d.c j) (zornConjugate z) ≠ 0
    have hDot : dot (zornConjugate (d.c j)) z = dot (d.c j) (zornConjugate z) := by
      simp [dot, zornConjugate, Fin.sum_univ_succ]
      ring
    rw [hDot]
  have hNo' (z : Vec 8 F) (hz : z ≠ 0) (hzq : zornNorm z = 0) :
      (activeVectorLabels e.c z).card ≠ 5 ∧ (activeVectorLabels e.c z).card ≠ 6 := by
    rw [hZs]
    exact hNoThird _ (zornConjugate_ne_zero hz) (by rwa [zornNorm_conjugate])
  have h4 := zorn_nonzero_first_active_card_lower e (zornConjugate_ne_zero hy0)
  rw [hYs] at h4
  have hNotFour : (activeVectorLabels d.b y).card ≠ 4 := by
    intro hY
    have hContra := zorn_short_eight_supports_intersect_of_no_five_six e
      (zornConjugate_ne_zero hy0) (zornConjugate_ne_zero hx)
      (by rwa [zornNorm_conjugate]) (by rwa [zornNorm_conjugate])
      (hYs.symm ▸ hY) (hXs.symm ▸ hX) hNo'
    rw [hYs, hXs] at hContra
    exact hContra hDis.symm
  obtain ⟨h5, h6, h7⟩ := hNoSecond y hy0 hyq
  omega

end OctonionRank
