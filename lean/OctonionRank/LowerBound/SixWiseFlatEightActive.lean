import OctonionRank.LowerBound.SixWiseFlatPencilFrame

/-! Ruling out null inputs with eight or nine active labels, and totally singular two-spaces
supported on at most ten labels, under six-wise independence in all modes and the absence of
ten-label six-dimensional spans. -/

namespace OctonionRank

namespace SixWiseFlat

open Module

variable {F : Type*} [Field F]

theorem zornNorm_eq_zero_of_mul_eq_zero_left {x y : Vec 8 F} (hy : y ≠ 0) (h : zorn x y = 0) :
    zornNorm x = 0 := by
  by_contra hx
  apply hy
  have h' := zorn_conjugate_left x y
  rw [h, zorn_zero_right] at h'
  exact (smul_eq_zero.mp h'.symm).resolve_left hx

theorem zornNorm_eq_zero_of_first_output {x z : Vec 8 F} (hx : x ≠ 0)
    (h : ∀ w, dot (zorn x w) z = 0) : zornNorm z = 0 := by
  have hu : zorn (zornConjugate x) (polarDualCoordinates z) = 0 := by
    apply zornPolarForm_nondegenerate.1
    intro w
    change zornPolar _ w = 0
    rw [zornPolar_symm, ← zorn_polar_adjoint, zornPolar_polarDualCoordinates]
    exact h w
  rw [← zornNorm_polarDualCoordinates]
  exact zornNorm_eq_zero_of_mul_eq_zero_right (zornConjugate_ne_zero hx) hu

variable [CharP F 2] [IsAlgClosed F] (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)

/-- No nonzero null first input has exactly eight active labels. -/
theorem zorn_no_eight_active_first (hS : ZornSixWise d) (hN : ZornNoTenFlat d) {x : Vec 8 F}
    (hx : x ≠ 0) (hq : zornNorm x = 0) : (activeLabels d x).card ≠ 8 := by
  classical
  intro h8
  set J := activeLabels d x with hJ
  obtain ⟨hbJ, hcJ⟩ := zorn_eight_active_ranks d hS hx hq h8
  rw [← hJ] at hbJ hcJ
  let Y := labelKernel d.b J
  let Z := labelKernel d.c J
  have hY : finrank F Y = 2 := by
    have := labelKernel_finrank d.b J
    change finrank F (labelKernel d.b J) = 2
    omega
  have hZ : finrank F Z = 2 := by
    have := labelKernel_finrank d.c J
    change finrank F (labelKernel d.c J) = 2
    omega
  have hYs : TotallySingular Y := active_second_kernel_totallySingular d hx
  have hZs : TotallySingular Z := by
    intro z hz
    apply zornNorm_eq_zero_of_first_output hx
    intro w
    rw [zorn_dot_expand d]
    apply Finset.sum_eq_zero
    intro t _
    by_cases ht : t ∈ J
    · rw [(mem_labelKernel _ _ _).mp hz t ht, mul_zero]
    · rw [show dot (d.a t) x = 0 by simpa [hJ, mem_activeLabels] using ht, zero_mul, zero_mul]
  have hEc : (Finset.univ \ J).card = 10 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, h8]
  have hYsub : subspaceSupport d.b Y ⊆ Finset.univ \ J := subspaceSupport_labelKernel_subset d.b J
  have hZsub : subspaceSupport d.c Z ⊆ Finset.univ \ J := subspaceSupport_labelKernel_subset d.c J
  obtain ⟨hY9, hYc, hYa⟩ := zorn_second_singular_pencil_support_nine d hS hN Y hY hYs
    (by have := Finset.card_le_card hYsub; omega)
  obtain ⟨hZ9, hZa, hZb⟩ := zorn_third_singular_pencil_support_nine d hS hN Z hZ hZs
    (by have := Finset.card_le_card hZsub; omega)
  have hA := fun I hI => (hS I hI).1
  have hSame : subspaceSupport d.b Y = subspaceSupport d.c Z := by
    by_contra hne
    apply zorn_cover_rank_six_contra d.a hA (fun T hT => (hN T hT).1) (S1 := subspaceSupport d.b Y)
      (S2 := subspaceSupport d.c Z) (by omega) (by omega) ?_ hYa hZa
    have hle := Finset.card_le_card (Finset.union_subset hYsub hZsub)
    have hgt : 9 < (subspaceSupport d.b Y ∪ subspaceSupport d.c Z).card := by
      by_contra hle9
      push Not at hle9
      apply hne
      have h1 : subspaceSupport d.b Y = subspaceSupport d.b Y ∪ subspaceSupport d.c Z :=
        Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)
      have h2 : subspaceSupport d.c Z = subspaceSupport d.b Y ∪ subspaceSupport d.c Z :=
        Finset.eq_of_subset_of_card_le Finset.subset_union_right (by omega)
      rw [h1, ← h2]
    omega
  set S := subspaceSupport d.b Y with hSdef
  have hYsupp : ∀ y ∈ Y, ∀ t ∉ S, dot (d.b t) y = 0 := fun y hy t ht => by
    by_contra hn
    exact ht ((mem_subspaceSupport _ _ _).mpr ⟨y, hy, hn⟩)
  have hZsupp : ∀ z ∈ Z, ∀ t ∉ S, dot (d.c t) z = 0 := fun z hz t ht => by
    by_contra hn
    rw [hSame] at ht
    exact ht ((mem_subspaceSupport _ _ _).mpr ⟨z, hz, hn⟩)
  -- the first annihilator of S
  let P := labelKernel d.a S
  have hP : finrank F P = 2 := by
    have := labelKernel_finrank d.a S
    change finrank F (labelKernel d.a S) = 2
    omega
  obtain ⟨y', hy', hy'0⟩ : ∃ y ∈ Y, y ≠ 0 := Submodule.exists_mem_ne_zero_of_ne_bot (by
    intro h
    rw [h, finrank_bot] at hY
    omega)
  have hPY (p : Vec 8 F) (hp : p ∈ P) (y : Vec 8 F) (hy : y ∈ Y) : zorn p y = 0 := by
    rw [zorn_eq_sum_smul d]
    apply Finset.sum_eq_zero
    intro t _
    by_cases ht : t ∈ S
    · rw [(mem_labelKernel _ _ _).mp hp t ht, zero_mul, zero_smul]
    · rw [hYsupp y hy t ht, mul_zero, zero_smul]
  have hPs : TotallySingular P := fun p hp =>
    zornNorm_eq_zero_of_mul_eq_zero_left hy'0 (hPY p hp y' hy')
  obtain ⟨p, hp, q, hq', hpqind, hPspan⟩ := exists_pair_basis hP
  have hp0 : p ≠ 0 := by
    intro h
    have := LinearIndependent.pair_iff.mp hpqind 1 0 (by rw [h]; simp)
    exact one_ne_zero this.1
  have hqp : ∀ s : F, q ≠ s • p := by
    intro s h
    have := LinearIndependent.pair_iff.mp hpqind (-s) 1 (by rw [h]; simp)
    exact one_ne_zero this.2
  have hPeq : ∀ v, v ∈ P ↔ v ∈ Submodule.span F {p, q} := by
    intro v
    constructor
    · intro hv
      obtain ⟨a, b, rfl⟩ := hPspan v hv
      exact Submodule.mem_span_pair.mpr ⟨a, b, rfl⟩
    · intro hv
      obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hv
      exact P.add_mem (P.smul_mem a hp) (P.smul_mem b hq')
  obtain ⟨X, hXk, hXi⟩ := zorn_singular_pencil_frame hp0 hqp (hPs p hp) (hPs q hq')
    (zornPolar_eq_zero_of_totallySingular hPs hp hq')
  have hYk (y : Vec 8 F) (hy : y ∈ Y) : zorn p y = 0 ∧ zorn q y = 0 :=
    ⟨hPY p hp y hy, hPY q hq' y hy⟩
  have hZk (z : Vec 8 F) (hz : z ∈ Z) :
      ∀ x' ∈ Submodule.span F {p, q}, ∀ w, dot (zorn x' w) z = 0 := by
    intro x' hx' w
    have hx'P := (hPeq x').mpr hx'
    rw [zorn_dot_expand d]
    apply Finset.sum_eq_zero
    intro t _
    by_cases ht : t ∈ S
    · rw [(mem_labelKernel _ _ _).mp hx'P t ht, zero_mul, zero_mul]
    · rw [hZsupp z hz t ht, mul_zero]
  apply zorn_nine_label_configuration_impossible d hS S hY9 hYa Y Z hY hZ hYsupp hZsupp
    (fun t ht => (mem_subspaceSupport _ _ _).mp ht)
    (fun t ht => by rw [hSame] at ht; exact (mem_subspaceSupport _ _ _).mp ht)
    (fun y hy z hz => ((hXk y z (hYk y hy).1 (hYk y hy).2 (hZk z hz)).2.2))
  · -- no four-active pair inside S
    intro y hy z hz hy0 hz0 hy7 hz7
    have h4y := zorn_sixWise_null_second_card d hS hy0 (hYs y hy) hy7
    have h4z := zorn_sixWise_null_third_card d hS hz0 (hZs z hz) hz7
    have h7 := (zorn_short_second_third_meet d hS hy0 hz0 h4y h4z).2
    have hsub : activeVectorLabels d.b y ∪ activeVectorLabels d.c z ⊆ S :=
      Finset.union_subset (activeVectorLabels_subset_of_supp d.b S (hYsupp y hy))
        (activeVectorLabels_subset_of_supp d.c S (hZsupp z hz))
    have hle := Submodule.finrank_mono (labelSpan_mono (F := F) d.a hsub)
    omega
  · exact fun y hy z hz => (hXk y z (hYk y hy).1 (hYk y hy).2 (hZk z hz)).1
  · exact fun y hy z hz => (hXk y z (hYk y hy).1 (hYk y hy).2 (hZk z hz)).2.1
  · intro y0 hy0 y1 hy1 z0 hz0 z1 hz1 hyind hzind c00 c01 c10 c11 hc
    apply hXi y0 y1 z0 z1 (hYk y0 hy0).1 (hYk y0 hy0).2 (hYk y1 hy1).1 (hYk y1 hy1).2
      (hZk z0 hz0) (hZk z1 hz1) hyind hzind
    exact (hPeq _).mp ((mem_labelKernel _ _ _).mpr hc)

theorem zorn_no_eight_active_second (hS : ZornSixWise d) (hN : ZornNoTenFlat d) {y : Vec 8 F}
    (hy : y ≠ 0) (hq : zornNorm y = 0) : (activeVectorLabels d.b y).card ≠ 8 := by
  let G := zornCycle (zornCycle d)
  have hA : activeLabels G y = activeVectorLabels d.b y := by
    rw [activeLabels, show G.a = d.b from funext (zornCycle_cycle_a d)]
  rw [← hA]
  exact zorn_no_eight_active_first G hS.cycle.cycle hN.cycle.cycle hy hq

theorem zorn_no_eight_active_third (hS : ZornSixWise d) (hN : ZornNoTenFlat d) {z : Vec 8 F}
    (hz : z ≠ 0) (hq : zornNorm z = 0) : (activeVectorLabels d.c z).card ≠ 8 := by
  let D := zornCycle d
  have hA : activeLabels D (zornOutputCycleInputEquiv z) = activeVectorLabels d.c z :=
    activeVectorLabels_of_dot d.c D.a zornOutputCycleInputEquiv (zornCycle_dot_a d) z
  rw [← hA]
  exact zorn_no_eight_active_first D hS.cycle hN.cycle (zornOutputCycleInputEquiv_ne_zero hz)
    ((zorn_output_cycle_input_equiv_norm z).trans hq)

omit [CharP F 2] in
/-- A totally singular first pencil whose roots have at most seven active labels is
impossible: two of its roots would be distinct four-active inputs. -/
theorem zorn_singular_pencil_short_roots_contra (hS : ZornSixWise d) (hN : ZornNoTenFlat d)
    (W : Submodule F (Vec 8 F)) (hW : finrank F W = 2) (hSing : TotallySingular W)
    (hroots : ∀ y ∈ W, y ≠ 0 → (activeLabels d y).card < (subspaceSupport d.a W).card →
      (activeLabels d y).card ≤ 7) : False := by
  classical
  have h8 : 8 ≤ (subspaceSupport d.a W).card := zorn_two_subspace_support_lower d W (by omega)
  obtain ⟨t, ht⟩ : (subspaceSupport d.a W).Nonempty := Finset.card_pos.mp (by omega)
  have hroot (s : Fin 18) (hs : s ∈ subspaceSupport d.a W) :
      ∃ r ∈ W, r ≠ 0 ∧ dot (d.a s) r = 0 ∧ (activeLabels d r).card = 4 := by
    obtain ⟨r, hr, hr0, hrs⟩ := pencil_exists_nonzero_root W hW (d.a s)
    refine ⟨r, hr, hr0, hrs, ?_⟩
    apply zorn_sixWise_null_first_card d hS hr0 (hSing r hr)
    apply hroots r hr hr0
    apply Finset.card_lt_card
    refine ⟨activeVectorLabels_subset_support d.a hr, fun h => ?_⟩
    exact (mem_activeLabels d r s).mp (h hs) hrs
  obtain ⟨r, hr, hr0, hrt, hr4⟩ := hroot t ht
  obtain ⟨t', ht'⟩ : (activeLabels d r).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨r', hr', hr'0, hr't, hr'4⟩ := hroot t' (activeVectorLabels_subset_support d.a hr ht')
  obtain ⟨s, hs⟩ := zorn_first_four_active_unique d hN hr0 hr4 hr'4
  rw [hs, dot_smul_right'] at hr't
  rcases mul_eq_zero.mp hr't with h | h
  · exact hr'0 (by rw [hs, h, zero_smul])
  · exact (mem_activeLabels d r t').mp ht' h

omit [CharP F 2] in
theorem zorn_second_singular_pencil_short_roots_contra (hS : ZornSixWise d) (hN : ZornNoTenFlat d)
    (W : Submodule F (Vec 8 F)) (hW : finrank F W = 2) (hSing : TotallySingular W)
    (hroots : ∀ y ∈ W, y ≠ 0 → (activeVectorLabels d.b y).card < (subspaceSupport d.b W).card →
      (activeVectorLabels d.b y).card ≤ 7) : False := by
  let G := zornCycle (zornCycle d)
  have hGa : G.a = d.b := funext (zornCycle_cycle_a d)
  apply zorn_singular_pencil_short_roots_contra G hS.cycle.cycle hN.cycle.cycle W hW hSing
  intro y hy hy0 hlt
  have h := hroots y hy hy0
  rw [activeLabels, hGa] at hlt ⊢
  exact h hlt

omit [CharP F 2] in
theorem zorn_third_singular_pencil_short_roots_contra (hS : ZornSixWise d) (hN : ZornNoTenFlat d)
    (W : Submodule F (Vec 8 F)) (hW : finrank F W = 2) (hSing : TotallySingular W)
    (hroots : ∀ z ∈ W, z ≠ 0 → (activeVectorLabels d.c z).card < (subspaceSupport d.c W).card →
      (activeVectorLabels d.c z).card ≤ 7) : False := by
  let D := zornCycle d
  have hSupp := subspaceSupport_map_of_dot d.c D.a zornOutputCycleInputEquiv (zornCycle_dot_a d) W
  apply zorn_singular_pencil_short_roots_contra D hS.cycle hN.cycle
    (W.map zornOutputCycleInputEquiv.toLinearMap) (by rw [LinearEquiv.finrank_map_eq]; exact hW)
    ((totallySingular_map_cycle W).mpr hSing)
  rintro _ ⟨z, hz, rfl⟩ hz0 hlt
  have hA : activeLabels D (zornOutputCycleInputEquiv z) = activeVectorLabels d.c z :=
    activeVectorLabels_of_dot d.c D.a zornOutputCycleInputEquiv (zornCycle_dot_a d) z
  change (activeLabels D (zornOutputCycleInputEquiv z)).card < _ at hlt
  change (activeLabels D (zornOutputCycleInputEquiv z)).card ≤ 7
  rw [hA, hSupp] at hlt
  rw [hA]
  exact hroots z hz (fun h => hz0 (by change zornOutputCycleInputEquiv z = 0; rw [h, map_zero])) hlt

/-- No nonzero null first input has exactly nine active labels. -/
theorem zorn_no_nine_active_first (hS : ZornSixWise d) (hN : ZornNoTenFlat d) {x : Vec 8 F}
    (hx : x ≠ 0) (hq : zornNorm x = 0) : (activeLabels d x).card ≠ 9 := by
  classical
  intro h9
  set J := activeLabels d x with hJ
  have hEc : (Finset.univ \ J).card = 9 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, h9]
  rcases zorn_nine_active_ranks d hS hx hq h9 with hb | hc
  · rw [← hJ] at hb
    let Y := labelKernel d.b J
    have hY : finrank F Y = 2 := by
      have := labelKernel_finrank d.b J
      change finrank F (labelKernel d.b J) = 2
      omega
    have hYsub : (subspaceSupport d.b Y).card ≤ 9 := by
      have := Finset.card_le_card (subspaceSupport_labelKernel_subset d.b J)
      rw [hEc] at this
      exact this
    apply zorn_second_singular_pencil_short_roots_contra d hS hN Y hY
      (active_second_kernel_totallySingular d hx)
    intro y hy hy0 hlt
    have h8 := zorn_no_eight_active_second d hS hN hy0
      (active_second_kernel_totallySingular d hx y hy)
    omega
  · rw [← hJ] at hc
    let Z := labelKernel d.c J
    have hZ : finrank F Z = 2 := by
      have := labelKernel_finrank d.c J
      change finrank F (labelKernel d.c J) = 2
      omega
    have hZsub : (subspaceSupport d.c Z).card ≤ 9 := by
      have := Finset.card_le_card (subspaceSupport_labelKernel_subset d.c J)
      rw [hEc] at this
      exact this
    have hZs : TotallySingular Z := by
      intro z hz
      apply zornNorm_eq_zero_of_first_output hx
      intro w
      rw [zorn_dot_expand d]
      apply Finset.sum_eq_zero
      intro t _
      by_cases ht : t ∈ J
      · rw [(mem_labelKernel _ _ _).mp hz t ht, mul_zero]
      · rw [show dot (d.a t) x = 0 by simpa [hJ, mem_activeLabels] using ht, zero_mul, zero_mul]
    apply zorn_third_singular_pencil_short_roots_contra d hS hN Z hZ hZs
    intro z hz hz0 hlt
    have h8 := zorn_no_eight_active_third d hS hN hz0 (hZs z hz)
    omega

theorem zorn_no_nine_active_second (hS : ZornSixWise d) (hN : ZornNoTenFlat d) {y : Vec 8 F}
    (hy : y ≠ 0) (hq : zornNorm y = 0) : (activeVectorLabels d.b y).card ≠ 9 := by
  let G := zornCycle (zornCycle d)
  have hA : activeLabels G y = activeVectorLabels d.b y := by
    rw [activeLabels, show G.a = d.b from funext (zornCycle_cycle_a d)]
  rw [← hA]
  exact zorn_no_nine_active_first G hS.cycle.cycle hN.cycle.cycle hy hq

theorem zorn_no_nine_active_third (hS : ZornSixWise d) (hN : ZornNoTenFlat d) {z : Vec 8 F}
    (hz : z ≠ 0) (hq : zornNorm z = 0) : (activeVectorLabels d.c z).card ≠ 9 := by
  let D := zornCycle d
  have hA : activeLabels D (zornOutputCycleInputEquiv z) = activeVectorLabels d.c z :=
    activeVectorLabels_of_dot d.c D.a zornOutputCycleInputEquiv (zornCycle_dot_a d) z
  rw [← hA]
  exact zorn_no_nine_active_first D hS.cycle hN.cycle (zornOutputCycleInputEquiv_ne_zero hz)
    ((zorn_output_cycle_input_equiv_norm z).trans hq)

/-- A nonzero null first input with at most ten active labels has four or ten. -/
theorem zorn_null_first_card_four_or_ten (hS : ZornSixWise d) (hN : ZornNoTenFlat d)
    {x : Vec 8 F} (hx : x ≠ 0) (hq : zornNorm x = 0) (h10 : (activeLabels d x).card ≤ 10) :
    (activeLabels d x).card = 4 ∨ (activeLabels d x).card = 10 := by
  have h8 := zorn_no_eight_active_first d hS hN hx hq
  have h9 := zorn_no_nine_active_first d hS hN hx hq
  by_cases h7 : (activeLabels d x).card ≤ 7
  · exact Or.inl (zorn_sixWise_null_first_card d hS hx hq h7)
  · right
    omega

theorem zorn_null_second_card_four_or_ten (hS : ZornSixWise d) (hN : ZornNoTenFlat d)
    {y : Vec 8 F} (hy : y ≠ 0) (hq : zornNorm y = 0) (h10 : (activeVectorLabels d.b y).card ≤ 10) :
    (activeVectorLabels d.b y).card = 4 ∨ (activeVectorLabels d.b y).card = 10 := by
  have h8 := zorn_no_eight_active_second d hS hN hy hq
  have h9 := zorn_no_nine_active_second d hS hN hy hq
  by_cases h7 : (activeVectorLabels d.b y).card ≤ 7
  · exact Or.inl (zorn_sixWise_null_second_card d hS hy hq h7)
  · right
    omega

theorem zorn_null_third_card_four_or_ten (hS : ZornSixWise d) (hN : ZornNoTenFlat d)
    {z : Vec 8 F} (hz : z ≠ 0) (hq : zornNorm z = 0) (h10 : (activeVectorLabels d.c z).card ≤ 10) :
    (activeVectorLabels d.c z).card = 4 ∨ (activeVectorLabels d.c z).card = 10 := by
  have h8 := zorn_no_eight_active_third d hS hN hz hq
  have h9 := zorn_no_nine_active_third d hS hN hz hq
  by_cases h7 : (activeVectorLabels d.c z).card ≤ 7
  · exact Or.inl (zorn_sixWise_null_third_card d hS hz hq h7)
  · right
    omega

/-- No totally singular first two-space is supported on at most ten labels. -/
theorem zorn_no_sparse_singular_pencil (hS : ZornSixWise d) (hN : ZornNoTenFlat d)
    (W : Submodule F (Vec 8 F)) (hW : finrank F W = 2) (hSing : TotallySingular W)
    (h10 : (subspaceSupport d.a W).card ≤ 10) : False := by
  apply zorn_singular_pencil_short_roots_contra d hS hN W hW hSing
  intro y hy hy0 hlt
  have h8 := zorn_no_eight_active_first d hS hN hy0 (hSing y hy)
  have h9 := zorn_no_nine_active_first d hS hN hy0 (hSing y hy)
  omega

end SixWiseFlat

end OctonionRank
