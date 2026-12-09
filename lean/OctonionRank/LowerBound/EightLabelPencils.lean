import OctonionRank.LowerBound.DisjointShorts
import OctonionRank.LowerBound.NullPencilGeometry

namespace OctonionRank

open Module
open scoped BigOperators

variable {F : Type*} [Field F] [CharP F 2] [IsAlgClosed F]

theorem zorn_no_short_in_eight_label_null_pencil
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (W : Submodule F (Vec 8 F)) (hW : finrank F W = 2) (hSing : TotallySingular W)
    (hW8 : (subspaceSupport d.a W).card = 8)
    (hNoSecond : ∀ y : Vec 8 F, y ≠ 0 → zornNorm y = 0 →
      (activeVectorLabels d.b y).card ≠ 5 ∧ (activeVectorLabels d.b y).card ≠ 6 ∧
        (activeVectorLabels d.b y).card ≠ 7)
    (hNoThird : ∀ z : Vec 8 F, z ≠ 0 → zornNorm z = 0 →
      (activeVectorLabels d.c z).card ≠ 5 ∧ (activeVectorLabels d.c z).card ≠ 6)
    (x : Vec 8 F) (hx : x ∈ W) (hx0 : x ≠ 0) :
    (activeLabels d x).card ≠ 4 := by
  classical
  intro hX
  let A := subspaceSupport d.a W
  let D := Finset.univ \ A
  let Y := labelKernel d.b A
  have hD : D.card = 10 := by
    change (Finset.univ \ A).card = 10
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin]
    change A.card = 8 at hW8
    omega
  have hContained (u : Vec 8 F) (hu : u ∈ W) : activeLabels d u ⊆ A := by
    intro i hi
    exact (mem_subspaceSupport _ _ _).mpr ⟨u, hu, (mem_activeLabels _ _ _).mp hi⟩
  have hDisjoint (y : Vec 8 F) (hy : y ∈ Y) :
      ∀ u ∈ W, Disjoint (activeLabels d u) (activeVectorLabels d.b y) := by
    intro u hu
    exact Finset.disjoint_left.mpr
      (fun i hi hj => (mem_activeVectorLabels _ _ _).mp hj
        ((mem_labelKernel _ _ _).mp hy i (hContained u hu hi)))
  have hEvalZero (u y : Vec 8 F) (hu : u ∈ W) (hy : y ∈ Y) : zorn u y = 0 := by
    rw [← eval_zornTensor, d.eval_eq]
    funext o
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i ∈ A
    · rw [(mem_labelKernel _ _ _).mp hy i hi, mul_zero, zero_mul]
    · have hn : i ∉ activeLabels d u := fun h => hi (hContained u hu h)
      have hz : dot (d.a i) u = 0 := by simpa only [mem_activeLabels, not_not] using hn
      rw [hz, zero_mul, zero_mul]
  obtain ⟨u, hu, hU⟩ := exists_pencil_input_realizing_support d.a W hW
  change activeLabels d u = A at hU
  have hu0 : u ≠ 0 := by
    intro hz
    have h0 : activeLabels d (0 : Vec 8 F) = ∅ := by
      ext i
      simp [mem_activeLabels, dot]
    rw [hz, h0] at hU
    change A.card = 8 at hW8
    rw [← hU, Finset.card_empty] at hW8
    omega
  have hs := zorn_null_eight_label_exact_ranks d u hu0 (hSing u hu) (hU.symm ▸ hW8)
  rw [inputRows_rank, outputColumns_rank, hU] at hs
  have hY : finrank F Y = 2 := by
    have h := labelKernel_finrank d.b A
    change finrank F Y + finrank F (labelSpan (F := F) d.b A) = 8 at h
    omega
  have hBig : ¬ W ≤ Submodule.span F {x} := by
    intro h
    have hh := Submodule.finrank_mono h
    rw [finrank_span_singleton hx0, hW] at hh
    omega
  obtain ⟨q, hq, hqNon⟩ := IsConcreteLE.not_le_iff_exists.mp hBig
  have hIndependent (s : F) : q ≠ s • x := by
    intro h
    exact hqNon (h.symm ▸ Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x))
  have hPolar : zornPolar x q = 0 :=
    zornPolar_eq_zero_of_totallySingular hSing hx hq
  obtain ⟨hKernelDim, hImageDim, hProducts⟩ :=
    zorn_null_pencil_geometry hx0 hIndependent (hSing x hx) (hSing q hq) hPolar
  have hKernel : Y = zornCommonRightKernel x q := by
    apply Submodule.eq_of_le_of_finrank_le _ (by omega)
    exact fun y hy => ⟨hEvalZero x y hx hy, hEvalZero q y hq hy⟩
  have hImage : zornPencilImage x q = labelSpan (F := F) d.c A := by
    apply Submodule.eq_of_le_of_finrank_le _ (by omega)
    apply sup_le
    · have h := zorn_first_output_range_le d x
      rw [outputColumns_range_eq_labelSpan] at h
      exact h.trans (labelSpan_mono d.c (hContained x hx))
    · have h := zorn_first_output_range_le d q
      rw [outputColumns_range_eq_labelSpan] at h
      exact h.trans (labelSpan_mono d.c (hContained q hq))
  have hOutput : finrank F (labelSpan (F := F) d.c D) = 8 := by
    have hzK : labelKernel d.c D = ⊥ := by
      apply le_antisymm _ bot_le
      intro z hz
      have hprod (t y : Vec 8 F) (hy : y ∈ Y) : dot z (zorn t y) = 0 := by
        rw [← eval_zornTensor, d.eval_eq]
        change (∑ o, z o * ∑ i, dot (d.a i) t * dot (d.b i) y * d.c i o) = 0
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_eq_zero
        intro i _
        by_cases hi : i ∈ A
        · rw [(mem_labelKernel _ _ _).mp hy i hi]
          simp
        · have hz' := (mem_labelKernel _ _ _).mp hz i
            (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩)
          have hsum : ∑ o, z o * (dot (d.a i) t * dot (d.b i) y * d.c i o) =
              (dot (d.a i) t * dot (d.b i) y) * dot (d.c i) z := by
            change _ = (dot (d.a i) t * dot (d.b i) y) * ∑ o, d.c i o * z o
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro o _
            ring
          rw [hsum, hz', mul_zero]
      have hSpan : labelSpan (F := F) d.c A ≤ (dotLinear z).ker := by
        rw [← hImage, ← hProducts, ← hKernel]
        apply Submodule.span_le.mpr
        rintro _ ⟨t, y, hy, rfl⟩
        exact hprod t y hy
      have hAll (i : Fin 18) : dot (d.c i) z = 0 := by
        by_cases hi : i ∈ A
        · have hz' : dot z (d.c i) = 0 := hSpan (Submodule.subset_span ⟨i,hi,rfl⟩)
          simpa only [dot, mul_comm] using hz'
        · exact (mem_labelKernel _ _ _).mp hz i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩)
      rw [Submodule.mem_bot]
      have hEval (t : Vec 8 F) : dot (zorn zornOne t) z = 0 := by
        rw [← eval_zornTensor, d.eval_eq]
        change (∑ o, (∑ i, dot (d.a i) zornOne * dot (d.b i) t * d.c i o) * z o) = 0
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_eq_zero
        intro i _
        simp only [mul_assoc, ← Finset.mul_sum]
        change dot (d.a i) zornOne * (dot (d.b i) t * dot (d.c i) z) = 0
        simp [hAll]
      funext j
      simpa [zorn_one_left, dot, Pi.single_apply, ite_mul] using hEval (Pi.single j 1)
    have h := labelKernel_finrank d.c D
    rw [hzK, finrank_bot, zero_add] at h
    exact h
  have hYMin (y : Vec 8 F) (hy : y ∈ Y) (hy0 : y ≠ 0) :
      9 ≤ (activeVectorLabels d.b y).card := by
    have hyq := zornNorm_eq_zero_of_mul_eq_zero_right hx0 (hEvalZero x y hx hy)
    have hDis := hDisjoint y hy x hx
    let e := d.toZornTrilinear.swapFirstSecond.toCoordinate
    have h4 := zorn_nonzero_first_active_card_lower e (zornConjugate_ne_zero hy0)
    change 4 ≤ (activeLabels d.toZornTrilinear.swapFirstSecond.toCoordinate (zornConjugate y)).card at h4
    rw [zorn_swapFirstSecond_active] at h4
    have hNot4 : (activeVectorLabels d.b y).card ≠ 4 :=
      fun h => zorn_opposite_short_supports_intersect d hx0 hy0 (hSing x hx) hyq hX h hDis
    have hNot8 : (activeVectorLabels d.b y).card ≠ 8 :=
      fun h => zorn_short_eight_supports_intersect_of_no_five_six d hx0 hy0
        (hSing x hx) hyq hX h hNoThird hDis
    obtain ⟨h5,h6,h7⟩ := hNoSecond y hy0 hyq
    omega
  have hErase (i : Fin 18) (hi : i ∈ D) :
      finrank F (labelSpan (F := F) d.c (D.erase i)) ≤ 7 := by
    obtain ⟨y, hy, hy0, hRoot⟩ := pencil_exists_nonzero_root Y hY (d.b i)
    let B := activeVectorLabels d.b y
    have hSub : B ⊆ D.erase i := by
      intro j hj
      refine Finset.mem_erase.mpr ⟨?_, ?_⟩
      · rintro rfl
        exact (mem_activeVectorLabels _ _ _).mp hj hRoot
      · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hjA =>
          (mem_activeVectorLabels _ _ _).mp hj ((mem_labelKernel _ _ _).mp hy j hjA)⟩
    have hDE : (D.erase i).card = 9 := by rw [Finset.card_erase_of_mem hi, hD]
    have hB9 : 9 ≤ B.card := hYMin y hy hy0
    have hEq := Finset.eq_of_subset_of_card_le hSub (show (D.erase i).card ≤ B.card by rwa [hDE])
    have hBCard : B.card = 9 := by rw [hEq, hDE]
    have ha := zorn_first_eight_label_rank d B (by omega)
    have hyq := zornNorm_eq_zero_of_mul_eq_zero_right hx0 (hEvalZero x y hx hy)
    have hRank := zorn_second_null_active_rank_le d hy0 hyq
    change finrank F (labelSpan (F := F) d.a B) + finrank F (labelSpan (F := F) d.c B) ≤
      4 + B.card at hRank
    rw [← hEq]
    omega
  have hDne : D.Nonempty := Finset.card_pos.mp (by omega)
  have hErased' (i : Fin 18) (hi : i ∈ D) :
      finrank F (labelSpan (F := F) d.c ((∅ ∪ D).erase i)) ≤ 7 := by
    rw [Finset.empty_union]
    exact hErase i hi
  have hSmall := finrank_labelSpan_le_of_erasures (F := F) d.c ∅ D 7
    (Finset.disjoint_empty_left D) hDne hErased' (by omega)
  rw [Finset.empty_union, hOutput] at hSmall
  omega

theorem zorn_null_pencil_support_ge_nine
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (W : Submodule F (Vec 8 F)) (hW : finrank F W = 2) (hSing : TotallySingular W)
    (hNoFirst : ∀ x : Vec 8 F, x ≠ 0 → zornNorm x = 0 →
      (activeLabels d x).card ≠ 5 ∧ (activeLabels d x).card ≠ 6 ∧
        (activeLabels d x).card ≠ 7)
    (hNoSecond : ∀ y : Vec 8 F, y ≠ 0 → zornNorm y = 0 →
      (activeVectorLabels d.b y).card ≠ 5 ∧ (activeVectorLabels d.b y).card ≠ 6 ∧
        (activeVectorLabels d.b y).card ≠ 7)
    (hNoThird : ∀ z : Vec 8 F, z ≠ 0 → zornNorm z = 0 →
      (activeVectorLabels d.c z).card ≠ 5 ∧ (activeVectorLabels d.c z).card ≠ 6) :
    9 ≤ (subspaceSupport d.a W).card := by
  classical
  by_contra! hSmall
  let A := subspaceSupport d.a W
  have h8 := zorn_two_subspace_support_lower d W hW.ge
  change 8 ≤ A.card at h8
  change A.card < 9 at hSmall
  have hA : A.card = 8 := by omega
  obtain ⟨i, hi⟩ : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x, hx, hx0, hxRoot⟩ := pencil_exists_nonzero_root W hW (d.a i)
  have hSub : activeLabels d x ⊆ A.erase i := by
    intro j hj
    refine Finset.mem_erase.mpr ⟨?_, (mem_subspaceSupport _ _ _).mpr
      ⟨x, hx, (mem_activeLabels _ _ _).mp hj⟩⟩
    rintro rfl
    exact (mem_activeLabels _ _ _).mp hj hxRoot
  have h7 := Finset.card_le_card hSub
  rw [Finset.card_erase_of_mem hi, hA] at h7
  have h4 := zorn_nonzero_first_active_card_lower d hx0
  obtain ⟨hn5, hn6, hn7⟩ := hNoFirst x hx0 (hSing x hx)
  have hx4 : (activeLabels d x).card = 4 := by omega
  exact zorn_no_short_in_eight_label_null_pencil d W hW hSing hA hNoSecond hNoThird x hx hx0 hx4

omit [CharP F 2] [IsAlgClosed F] in
theorem zorn_cycle_output_to_first_supports {r : ℕ}
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) r) (x y z : Vec 8 F) :
    let d' := d.toZornTrilinear.swapSecondThird.swapFirstSecond.toCoordinate
    activeLabels d' (zornConjugate (polarDualCoordinates z)) = activeVectorLabels d.c z ∧
    activeVectorLabels d'.b x = activeLabels d x ∧
    activeVectorLabels d'.c (polarDualCoordinates (zornConjugate y)) = activeVectorLabels d.b y := by
  refine ⟨?_, ?_, ?_⟩
  · ext i
    rw [mem_activeLabels, mem_activeVectorLabels]
    change dot (polarDualCoordinates (zornConjugate (d.c i)))
      (zornConjugate (polarDualCoordinates z)) ≠ 0 ↔ _
    rw [← zornPolar_eq_dot_polarDual, zornPolar_conjugate, zornPolar_polarDualCoordinates]
  · ext i
    rw [mem_activeVectorLabels, mem_activeLabels]
    change dot (polarDualCoordinates (zornConjugate
      (zornConjugate (polarDualCoordinates (d.a i))))) x ≠ 0 ↔ _
    simp only [polarDualCoordinates_involutive, zornConjugate_involutive]
  · ext i
    rw [mem_activeVectorLabels, mem_activeVectorLabels]
    change dot (zornConjugate (polarDualCoordinates (d.b i)))
      (polarDualCoordinates (zornConjugate y)) ≠ 0 ↔ _
    rw [← zornPolar_polarDualCoordinates, polarDualCoordinates_involutive, zornPolar_conjugate,
      ← dot_polarDualCoordinates]

theorem zorn_output_null_pencil_support_ge_nine
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (W : Submodule F (Vec 8 F)) (hW : finrank F W = 2) (hSing : TotallySingular W)
    (hNoFirst : ∀ x : Vec 8 F, x ≠ 0 → zornNorm x = 0 →
      (activeLabels d x).card ≠ 5 ∧ (activeLabels d x).card ≠ 6 ∧
        (activeLabels d x).card ≠ 7)
    (hNoSecond : ∀ y : Vec 8 F, y ≠ 0 → zornNorm y = 0 →
      (activeVectorLabels d.b y).card ≠ 5 ∧ (activeVectorLabels d.b y).card ≠ 6)
    (hNoThird : ∀ z : Vec 8 F, z ≠ 0 → zornNorm z = 0 →
      (activeVectorLabels d.c z).card ≠ 5 ∧ (activeVectorLabels d.c z).card ≠ 6 ∧
        (activeVectorLabels d.c z).card ≠ 7) :
    9 ≤ (subspaceSupport d.c W).card := by
  let d' := d.toZornTrilinear.swapSecondThird.swapFirstSecond.toCoordinate
  let L : Vec 8 F →ₗ[F] Vec 8 F := zornConjugateLinear.comp polarDualCoordinatesLinear
  let W' := W.map L
  have hL : Function.Injective L :=
    (Function.LeftInverse.injective zornConjugate_involutive).comp
      (Function.LeftInverse.injective polarDualCoordinates_involutive)
  have hDim : finrank F W' = 2 := (Submodule.equivMapOfInjective L hL W).finrank_eq.symm.trans hW
  have hNorm (z : Vec 8 F) : zornNorm (L z) = zornNorm z := by
    change zornNorm (zornConjugate (polarDualCoordinates z)) = _
    rw [zornNorm_conjugate, zornNorm_polarDualCoordinates]
  have hSing' : TotallySingular W' := by
    rintro _ ⟨z, hz, rfl⟩
    rw [hNorm, hSing z hz]
  have hActive (z : Vec 8 F) : activeLabels d' (L z) = activeVectorLabels d.c z :=
    (zorn_cycle_output_to_first_supports d 0 0 z).1
  have hSupp : subspaceSupport d'.a W' = subspaceSupport d.c W := by
    ext i
    rw [mem_subspaceSupport, mem_subspaceSupport]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, h⟩
      have hi := (mem_activeLabels d' (L z) i).mpr h
      rw [hActive] at hi
      exact ⟨z,hz,(mem_activeVectorLabels _ _ _).mp hi⟩
    · rintro ⟨z, hz, h⟩
      have hi := (mem_activeVectorLabels _ _ _).mpr h
      rw [← hActive] at hi
      exact ⟨L z, ⟨z,hz,rfl⟩, (mem_activeLabels _ _ _).mp hi⟩
  rw [← hSupp]
  apply zorn_null_pencil_support_ge_nine d' W' hDim hSing'
  · intro x hx hxq
    let z := polarDualCoordinates (zornConjugate x)
    have he : L z = x := by
      change zornConjugate (polarDualCoordinates (polarDualCoordinates (zornConjugate x))) = x
      rw [polarDualCoordinates_involutive, zornConjugate_involutive]
    have hz0 : z ≠ 0 := by
      intro h
      apply hx
      rw [← he, h, map_zero]
    have hzq : zornNorm z = 0 := by rwa [← hNorm, he]
    rw [← he, hActive]
    exact hNoThird z hz0 hzq
  · intro y hy hyq
    have h := (zorn_cycle_output_to_first_supports d y 0 0).2.1
    change activeVectorLabels d'.b y = _ at h
    rw [h]
    exact hNoFirst y hy hyq
  · intro z hz hzq
    let y := zornConjugate (polarDualCoordinates z)
    have he : polarDualCoordinates (zornConjugate y) = z := by
      dsimp only [y]
      rw [zornConjugate_involutive, polarDualCoordinates_involutive]
    have hy0 : y ≠ 0 := fun h => hz (hL (h.trans (map_zero L).symm))
    have hyq : zornNorm y = 0 := (hNorm z).trans hzq
    have h := (zorn_cycle_output_to_first_supports d 0 y 0).2.2
    change activeVectorLabels d'.c (polarDualCoordinates (zornConjugate y)) = _ at h
    rw [he] at h
    rw [h]
    exact hNoSecond y hy0 hyq

end OctonionRank
