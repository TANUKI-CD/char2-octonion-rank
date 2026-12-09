import OctonionRank.Statements.ExclusionStatements
import OctonionRank.LowerBound.SmallCircuitCapacity

/-! Basic facts in the six-wise independent branch: the hypotheses as predicates, the cyclic
mode change, label-rank bookkeeping, Sylvester's inequality at null slices, the null activity
rules, and the uniqueness of four-active inputs in each mode. -/

namespace OctonionRank

namespace SixWiseFlat

open Module

variable {F : Type*} [Field F]

/-- Every six coefficient vectors are independent, in each of the three modes. -/
def ZornSixWise (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) : Prop :=
  ∀ I : Finset (Fin 18), I.card = 6 →
    finrank F (labelSpan (F := F) d.a I) = 6 ∧ finrank F (labelSpan (F := F) d.b I) = 6 ∧
    finrank F (labelSpan (F := F) d.c I) = 6

/-- Every ten coefficient vectors span at least seven dimensions, in each of the three modes. -/
def ZornNoTenFlat (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) : Prop :=
  ∀ T : Finset (Fin 18), T.card = 10 →
    7 ≤ finrank F (labelSpan (F := F) d.a T) ∧ 7 ≤ finrank F (labelSpan (F := F) d.b T) ∧
    7 ≤ finrank F (labelSpan (F := F) d.c T)

/-- The cyclic mode change. Its first family is the old third family, its second family the old
first family, and its third family the old second family. -/
abbrev zornCycle {r : ℕ} (d : Decomposition (zornTensor : Tensor 8 8 8 F) r) :
    Decomposition (zornTensor : Tensor 8 8 8 F) r :=
  d.toZornTrilinear.swapSecondThird.swapFirstSecond.toCoordinate

theorem zornCycle_dot_a {r : ℕ} (d : Decomposition (zornTensor : Tensor 8 8 8 F) r)
    (i : Fin r) (x : Vec 8 F) :
    dot ((zornCycle d).a i) (zornOutputCycleInputEquiv x) = dot (d.c i) x := by
  change dot (polarDualCoordinates (zornConjugate (d.c i)))
    (zornConjugate (polarDualCoordinates x)) = _
  simp [dot, Fin.sum_univ_succ, polarDualCoordinates, zornConjugate]
  ring

theorem zornCycle_b {r : ℕ} (d : Decomposition (zornTensor : Tensor 8 8 8 F) r) (i : Fin r) :
    (zornCycle d).b i = d.a i := by
  change polarDualCoordinates (zornConjugate (zornConjugate (polarDualCoordinates (d.a i)))) = _
  rw [zornConjugate_involutive, polarDualCoordinates_involutive]

theorem zornCycle_dot_c {r : ℕ} (d : Decomposition (zornTensor : Tensor 8 8 8 F) r)
    (i : Fin r) (x : Vec 8 F) :
    dot ((zornCycle d).c i) (zornOutputCycleInputEquiv x) = dot (d.b i) x := by
  change dot (zornConjugate (polarDualCoordinates (d.b i)))
    (zornConjugate (polarDualCoordinates x)) = _
  simp [dot, Fin.sum_univ_succ, polarDualCoordinates, zornConjugate]
  ring

theorem zornCycle_cycle_a {r : ℕ} (d : Decomposition (zornTensor : Tensor 8 8 8 F) r) (i : Fin r) :
    (zornCycle (zornCycle d)).a i = d.b i := by
  change polarDualCoordinates (zornConjugate (zornConjugate (polarDualCoordinates (d.b i)))) = _
  rw [zornConjugate_involutive, polarDualCoordinates_involutive]

section Transport

variable {r : ℕ} (u v : Fin r → Vec 8 F) (e : Vec 8 F ≃ₗ[F] Vec 8 F)

theorem labelKernel_map_of_dot (h : ∀ i x, dot (v i) (e x) = dot (u i) x) (S : Finset (Fin r)) :
    (labelKernel u S).map e.toLinearMap = labelKernel v S := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine (mem_labelKernel v S _).mpr fun i hi => ?_
    change dot (v i) (e x) = 0
    rw [h]
    exact (mem_labelKernel u S _).mp hx i hi
  · intro hy
    refine ⟨e.symm y, (mem_labelKernel u S _).mpr fun i hi => ?_, e.apply_symm_apply y⟩
    rw [← h, e.apply_symm_apply]
    exact (mem_labelKernel v S _).mp hy i hi

theorem finrank_labelSpan_of_dot (h : ∀ i x, dot (v i) (e x) = dot (u i) x)
    (S : Finset (Fin r)) :
    finrank F (labelSpan (F := F) v S) = finrank F (labelSpan (F := F) u S) := by
  have hu := labelKernel_finrank u S
  have hv := labelKernel_finrank v S
  rw [← labelKernel_map_of_dot u v e h, LinearEquiv.finrank_map_eq] at hv
  omega

theorem activeVectorLabels_of_dot (h : ∀ i x, dot (v i) (e x) = dot (u i) x) (x : Vec 8 F) :
    activeVectorLabels v (e x) = activeVectorLabels u x := by
  ext i
  rw [mem_activeVectorLabels, mem_activeVectorLabels, h]

theorem subspaceSupport_map_of_dot (h : ∀ i x, dot (v i) (e x) = dot (u i) x)
    (W : Submodule F (Vec 8 F)) :
    subspaceSupport v (W.map e.toLinearMap) = subspaceSupport u W := by
  ext i
  rw [mem_subspaceSupport, mem_subspaceSupport]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, hn⟩
    exact ⟨x, hx, by rwa [← h]⟩
  · rintro ⟨x, hx, hn⟩
    exact ⟨e x, ⟨x, hx, rfl⟩, by rwa [h]⟩

end Transport

theorem zornOutputCycleInputEquiv_ne_zero {x : Vec 8 F} (hx : x ≠ 0) :
    zornOutputCycleInputEquiv x ≠ 0 := fun h =>
  hx (zornOutputCycleInputEquiv.injective (h.trans (map_zero _).symm))

theorem totallySingular_map_cycle (W : Submodule F (Vec 8 F)) :
    TotallySingular (W.map (zornOutputCycleInputEquiv (F := F)).toLinearMap) ↔
      TotallySingular W := by
  constructor
  · intro h x hx
    rw [← zorn_output_cycle_input_equiv_norm]
    exact h _ ⟨x, hx, rfl⟩
  · rintro h _ ⟨x, hx, rfl⟩
    change zornNorm (zornOutputCycleInputEquiv x) = 0
    rw [zorn_output_cycle_input_equiv_norm]
    exact h x hx

theorem ZornSixWise.cycle {d : Decomposition (zornTensor : Tensor 8 8 8 F) 18}
    (h : ZornSixWise d) : ZornSixWise (zornCycle d) := by
  intro I hI
  obtain ⟨ha, hb, hc⟩ := h I hI
  refine ⟨?_, ?_, ?_⟩
  · rw [finrank_labelSpan_of_dot d.c _ zornOutputCycleInputEquiv (zornCycle_dot_a d)]
    exact hc
  · rw [show (zornCycle d).b = d.a from funext (zornCycle_b d)]
    exact ha
  · rw [finrank_labelSpan_of_dot d.b _ zornOutputCycleInputEquiv (zornCycle_dot_c d)]
    exact hb

theorem ZornNoTenFlat.cycle {d : Decomposition (zornTensor : Tensor 8 8 8 F) 18}
    (h : ZornNoTenFlat d) : ZornNoTenFlat (zornCycle d) := by
  intro I hI
  obtain ⟨ha, hb, hc⟩ := h I hI
  refine ⟨?_, ?_, ?_⟩
  · rw [finrank_labelSpan_of_dot d.c _ zornOutputCycleInputEquiv (zornCycle_dot_a d)]
    exact hc
  · rw [show (zornCycle d).b = d.a from funext (zornCycle_b d)]
    exact ha
  · rw [finrank_labelSpan_of_dot d.b _ zornOutputCycleInputEquiv (zornCycle_dot_c d)]
    exact hb

section LabelRanks

variable {ι : Type*}

theorem labelSpan_union [DecidableEq ι] (v : ι → Vec 8 F) (S T : Finset ι) :
    labelSpan (F := F) v (S ∪ T) = labelSpan v S ⊔ labelSpan v T := by
  rw [labelSpan, labelSpan, labelSpan, Finset.coe_union, Set.image_union, Submodule.span_union]

theorem finrank_labelSpan_le_card (v : ι → Vec 8 F) (S : Finset ι) :
    finrank F (labelSpan (F := F) v S) ≤ S.card := by
  classical
  have h := finrank_span_finset_le_card (R := F) (S.image v)
  rw [Finset.coe_image] at h
  exact h.trans Finset.card_image_le

theorem finrank_labelSpan_le_add (v : ι → Vec 8 F) (S T : Finset ι) [DecidableEq ι] :
    finrank F (labelSpan (F := F) v (S ∪ T)) ≤
      finrank F (labelSpan (F := F) v S) + finrank F (labelSpan (F := F) v T) := by
  rw [labelSpan_union]
  exact Submodule.finrank_add_le_finrank_add_finrank _ _

variable (v : Fin 18 → Vec 8 F) (hv : ∀ I : Finset (Fin 18), I.card = 6 →
  finrank F (labelSpan (F := F) v I) = 6)
include hv

theorem six_le_finrank_labelSpan {S : Finset (Fin 18)} (hS : 6 ≤ S.card) :
    6 ≤ finrank F (labelSpan (F := F) v S) := by
  obtain ⟨I, hIS, hI⟩ := Finset.exists_subset_card_eq hS
  rw [← hv I hI]
  exact Submodule.finrank_mono (labelSpan_mono v hIS)

theorem finrank_labelSpan_eq_card {S : Finset (Fin 18)} (hS : S.card ≤ 6) :
    finrank F (labelSpan (F := F) v S) = S.card := by
  classical
  obtain ⟨I, hSI, -, hI⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ S) hS
    (by simp)
  have h6 := hv I hI
  have hU : S ∪ (I \ S) = I := Finset.union_sdiff_of_subset hSI
  have hle := finrank_labelSpan_le_add v S (I \ S)
  rw [hU, h6] at hle
  have h1 := finrank_labelSpan_le_card v (I \ S)
  have h2 := finrank_labelSpan_le_card v S
  rw [Finset.card_sdiff_of_subset hSI, hI] at h1
  omega

/-- Two rank-six label sets sharing at least six labels have rank-six union. -/
theorem finrank_labelSpan_union_eq_six {S T : Finset (Fin 18)}
    (hS : finrank F (labelSpan (F := F) v S) = 6) (hT : finrank F (labelSpan (F := F) v T) = 6)
    (hST : 6 ≤ (S ∩ T).card) :
    finrank F (labelSpan (F := F) v (S ∪ T)) = 6 := by
  have h6 := six_le_finrank_labelSpan v hv hST
  have hES : labelSpan (F := F) v (S ∩ T) = labelSpan v S :=
    Submodule.eq_of_le_of_finrank_le (labelSpan_mono v Finset.inter_subset_left) (by omega)
  have hET : labelSpan (F := F) v (S ∩ T) = labelSpan v T :=
    Submodule.eq_of_le_of_finrank_le (labelSpan_mono v Finset.inter_subset_right) (by omega)
  rw [labelSpan_union, ← hES, ← hET, sup_idem, hES, hS]

end LabelRanks

theorem seven_le_finrank_of_noTenFlat (v : Fin 18 → Vec 8 F)
    (hv : ∀ T : Finset (Fin 18), T.card = 10 → 7 ≤ finrank F (labelSpan (F := F) v T))
    {S : Finset (Fin 18)} (hS : 10 ≤ S.card) :
    7 ≤ finrank F (labelSpan (F := F) v S) := by
  obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq hS
  exact (hv T hT).trans (Submodule.finrank_mono (labelSpan_mono v hTS))

theorem two_le_finrank_of_pair {W : Submodule F (Vec 8 F)} {x y : Vec 8 F}
    (hx : x ∈ W) (hy : y ∈ W) (hx0 : x ≠ 0) (hxy : ∀ s : F, y ≠ s • x) : 2 ≤ finrank F W := by
  have hli : LinearIndependent F ![x, y] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    by_cases ht : t = 0
    · subst ht
      rw [zero_smul, add_zero] at hst
      exact ⟨(smul_eq_zero.mp hst).resolve_right hx0, rfl⟩
    · exfalso
      apply hxy (-(t⁻¹ * s))
      have h1 : t • y = -(s • x) := eq_neg_of_add_eq_zero_right hst
      calc y = t⁻¹ • (t • y) := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
        _ = -(t⁻¹ * s) • x := by rw [h1, smul_neg, smul_smul, neg_smul]
  have hle : Submodule.span F (Set.range ![x, y]) ≤ W := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact hx
    · exact hy
  have h := Submodule.finrank_mono hle
  rw [finrank_span_eq_card hli, Fintype.card_fin] at h
  exact h

section Sylvester

variable {r : ℕ}

/-- Sylvester's inequality at a nonzero null first input. -/
theorem zorn_null_opposing_rank_sum (d : Decomposition (zornTensor : Tensor 8 8 8 F) r)
    {x : Vec 8 F} (hx : x ≠ 0) (hq : zornNorm x = 0) :
    finrank F (labelSpan (F := F) d.b (activeLabels d x)) +
      finrank F (labelSpan (F := F) d.c (activeLabels d x)) ≤ 4 + (activeLabels d x).card := by
  have h := firstSlice_active_rank_lower d x
  rw [firstSlice_zorn_rank_at_null hx hq, outputColumns_rank, inputRows_rank] at h
  omega

theorem zorn_null_opposing_rank_lower (d : Decomposition (zornTensor : Tensor 8 8 8 F) r)
    {x : Vec 8 F} (hx : x ≠ 0) (hq : zornNorm x = 0) :
    4 ≤ finrank F (labelSpan (F := F) d.b (activeLabels d x)) ∧
      4 ≤ finrank F (labelSpan (F := F) d.c (activeLabels d x)) := by
  have h := firstSlice_rank_le_active d x
  rw [firstSlice_zorn_rank_at_null hx hq, outputColumns_rank, inputRows_rank] at h
  exact ⟨h.2, h.1⟩

theorem zorn_regular_active_card_lower (d : Decomposition (zornTensor : Tensor 8 8 8 F) r)
    {x : Vec 8 F} (hq : zornNorm x ≠ 0) : 8 ≤ (activeLabels d x).card := by
  have hs := (firstSlice_rank_le_active d x).1
  have hc := (outputColumns d (activeLabels d x)).rank_le_card_width
  rw [Fintype.card_coe] at hc
  rw [firstSlice_zorn_rank_at_regular hq] at hs
  omega

/-- Sylvester's inequality at a nonzero null second input. -/
theorem zorn_second_null_opposing_rank_sum (d : Decomposition (zornTensor : Tensor 8 8 8 F) r)
    {y : Vec 8 F} (hy : y ≠ 0) (hq : zornNorm y = 0) :
    finrank F (labelSpan (F := F) d.a (activeVectorLabels d.b y)) +
      finrank F (labelSpan (F := F) d.c (activeVectorLabels d.b y)) ≤
        4 + (activeVectorLabels d.b y).card := by
  let G := zornCycle (zornCycle d)
  have hA : activeLabels G y = activeVectorLabels d.b y := by
    rw [activeLabels, show G.a = d.b from funext (zornCycle_cycle_a d)]
  have h := zorn_null_opposing_rank_sum G hy hq
  rw [hA, finrank_labelSpan_of_dot d.c G.b zornOutputCycleInputEquiv
      (fun i x => by rw [show G.b i = (zornCycle d).a i from zornCycle_b _ i, zornCycle_dot_a]),
    finrank_labelSpan_of_dot d.a G.c zornOutputCycleInputEquiv
      (fun i x => by rw [zornCycle_dot_c, zornCycle_b])] at h
  omega

/-- Sylvester's inequality at a nonzero null third input. -/
theorem zorn_third_null_opposing_rank_sum (d : Decomposition (zornTensor : Tensor 8 8 8 F) r)
    {z : Vec 8 F} (hz : z ≠ 0) (hq : zornNorm z = 0) :
    finrank F (labelSpan (F := F) d.a (activeVectorLabels d.c z)) +
      finrank F (labelSpan (F := F) d.b (activeVectorLabels d.c z)) ≤
        4 + (activeVectorLabels d.c z).card := by
  let D := zornCycle d
  have hA : activeLabels D (zornOutputCycleInputEquiv z) = activeVectorLabels d.c z :=
    activeVectorLabels_of_dot d.c D.a zornOutputCycleInputEquiv (zornCycle_dot_a d) z
  have h := zorn_null_opposing_rank_sum D (zornOutputCycleInputEquiv_ne_zero hz)
    ((zorn_output_cycle_input_equiv_norm z).trans hq)
  rw [hA, show D.b = d.a from funext (zornCycle_b d),
    finrank_labelSpan_of_dot d.b D.c zornOutputCycleInputEquiv (zornCycle_dot_c d)] at h
  omega

end Sylvester

section NullActivity

variable (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)

/-- Under six-wise independence a nonzero null first input with at most seven active labels
has exactly four. -/
theorem zorn_sixWise_null_first_card (hS : ZornSixWise d) {x : Vec 8 F} (hx : x ≠ 0)
    (hq : zornNorm x = 0) (h7 : (activeLabels d x).card ≤ 7) : (activeLabels d x).card = 4 := by
  have h4 := zorn_nonzero_first_active_card_lower d hx
  have hsum := zorn_null_opposing_rank_sum d hx hq
  have hb := fun I hI => (hS I hI).2.1
  have hc := fun I hI => (hS I hI).2.2
  by_cases h6 : (activeLabels d x).card ≤ 6
  · rw [finrank_labelSpan_eq_card d.b hb h6, finrank_labelSpan_eq_card d.c hc h6] at hsum
    omega
  · have hb6 := six_le_finrank_labelSpan d.b hb (S := activeLabels d x) (by omega)
    have hc6 := six_le_finrank_labelSpan d.c hc (S := activeLabels d x) (by omega)
    omega

theorem zorn_sixWise_null_second_card (hS : ZornSixWise d) {y : Vec 8 F} (hy : y ≠ 0)
    (hq : zornNorm y = 0) (h7 : (activeVectorLabels d.b y).card ≤ 7) :
    (activeVectorLabels d.b y).card = 4 := by
  let G := zornCycle (zornCycle d)
  have hA : activeLabels G y = activeVectorLabels d.b y := by
    rw [activeLabels, show G.a = d.b from funext (zornCycle_cycle_a d)]
  rw [← hA] at h7 ⊢
  exact zorn_sixWise_null_first_card G hS.cycle.cycle hy hq h7

theorem zorn_sixWise_null_third_card (hS : ZornSixWise d) {z : Vec 8 F} (hz : z ≠ 0)
    (hq : zornNorm z = 0) (h7 : (activeVectorLabels d.c z).card ≤ 7) :
    (activeVectorLabels d.c z).card = 4 := by
  let D := zornCycle d
  have hA : activeLabels D (zornOutputCycleInputEquiv z) = activeVectorLabels d.c z :=
    activeVectorLabels_of_dot d.c D.a zornOutputCycleInputEquiv (zornCycle_dot_a d) z
  rw [← hA] at h7 ⊢
  exact zorn_sixWise_null_first_card D hS.cycle (zornOutputCycleInputEquiv_ne_zero hz)
    ((zorn_output_cycle_input_equiv_norm z).trans hq) h7

theorem zorn_second_active_card_lower {y : Vec 8 F} (hy : y ≠ 0) :
    4 ≤ (activeVectorLabels d.b y).card := by
  let G := zornCycle (zornCycle d)
  have hA : activeLabels G y = activeVectorLabels d.b y := by
    rw [activeLabels, show G.a = d.b from funext (zornCycle_cycle_a d)]
  rw [← hA]
  exact zorn_nonzero_first_active_card_lower G hy

theorem zorn_third_active_card_lower {z : Vec 8 F} (hz : z ≠ 0) :
    4 ≤ (activeVectorLabels d.c z).card := by
  let D := zornCycle d
  have hA : activeLabels D (zornOutputCycleInputEquiv z) = activeVectorLabels d.c z :=
    activeVectorLabels_of_dot d.c D.a zornOutputCycleInputEquiv (zornCycle_dot_a d) z
  rw [← hA]
  exact zorn_nonzero_first_active_card_lower D (zornOutputCycleInputEquiv_ne_zero hz)

end NullActivity

section Uniqueness

variable (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)

/-- Two inputs in one family, each with four active labels, are proportional when every ten
labels of that family span at least seven dimensions. -/
theorem zorn_four_active_unique_of_family (v : Fin 18 → Vec 8 F)
    (hv : ∀ T : Finset (Fin 18), T.card = 10 → 7 ≤ finrank F (labelSpan (F := F) v T))
    {x y : Vec 8 F} (hx : x ≠ 0) (hX : (activeVectorLabels v x).card = 4)
    (hY : (activeVectorLabels v y).card = 4) : ∃ s : F, y = s • x := by
  classical
  by_contra! hxy
  let T0 := Finset.univ \ (activeVectorLabels v x ∪ activeVectorLabels v y)
  have hT0 : 10 ≤ T0.card := by
    have h := Finset.card_union_le (activeVectorLabels v x) (activeVectorLabels v y)
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨T, hTT0, hT⟩ := Finset.exists_subset_card_eq hT0
  have hmem (w : Vec 8 F) (hw : activeVectorLabels v w ⊆ activeVectorLabels v x ∪
      activeVectorLabels v y) : w ∈ labelKernel v T := by
    refine (mem_labelKernel v T w).mpr fun i hi => ?_
    by_contra hn
    have hiw := hw ((mem_activeVectorLabels v w i).mpr hn)
    exact (Finset.mem_sdiff.mp (hTT0 hi)).2 hiw
  have h2 := two_le_finrank_of_pair (hmem x Finset.subset_union_left)
    (hmem y Finset.subset_union_right) hx hxy
  have hk := labelKernel_finrank v T
  have h7 := hv T hT
  omega

theorem zorn_first_four_active_unique (hN : ZornNoTenFlat d) {x y : Vec 8 F} (hx : x ≠ 0)
    (hX : (activeLabels d x).card = 4) (hY : (activeLabels d y).card = 4) :
    ∃ s : F, y = s • x :=
  zorn_four_active_unique_of_family d.a (fun T hT => (hN T hT).1) hx hX hY

theorem zorn_second_four_active_unique (hN : ZornNoTenFlat d) {x y : Vec 8 F} (hx : x ≠ 0)
    (hX : (activeVectorLabels d.b x).card = 4) (hY : (activeVectorLabels d.b y).card = 4) :
    ∃ s : F, y = s • x :=
  zorn_four_active_unique_of_family d.b (fun T hT => (hN T hT).2.1) hx hX hY

theorem zorn_third_four_active_unique (hN : ZornNoTenFlat d) {x y : Vec 8 F} (hx : x ≠ 0)
    (hX : (activeVectorLabels d.c x).card = 4) (hY : (activeVectorLabels d.c y).card = 4) :
    ∃ s : F, y = s • x :=
  zorn_four_active_unique_of_family d.c (fun T hT => (hN T hT).2.2) hx hX hY

end Uniqueness

end SixWiseFlat

end OctonionRank
