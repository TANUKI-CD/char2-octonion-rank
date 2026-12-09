import OctonionRank.LowerBound.SixWiseFlatEightActive

/-! Smaller flats in the branch without ten-label six-dimensional spans: the polar types of a
two-space, the exclusion of eight-label six-dimensional spans, and the four-active opposing
inputs at a ten-active null input. In the eight-label
case, at a ten-active null ray the second coefficients on the ten labels have a
common annihilator, which is killed by the whole pencil and hence by an anisotropic input. -/

namespace OctonionRank

namespace SixWiseFlat

open Module

variable {F : Type*} [Field F]

/-- A tangent pair in a subspace forces at least twelve supported labels. -/
theorem zorn_tangent_support_lower {r : ℕ} (d : Decomposition (zornTensor : Tensor 8 8 8 F) r)
    (W : Submodule F (Vec 8 F)) {u p : Vec 8 F} (hu : u ∈ W) (hp : p ∈ W)
    (hun : zornNorm u ≠ 0) (hp0 : p ≠ 0) (hpn : zornNorm p = 0) (hup : zornPolar u p = 0) :
    12 ≤ (subspaceSupport d.a W).card := by
  have hle : (zornTangentColumns u p).mulVecLin.range ≤ W := by
    rintro _ ⟨c, rfl⟩
    have he : (zornTangentColumns u p).mulVecLin c = c 0 • u + c 1 • p := by
      funext i
      simp [zornTangentColumns, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    rw [he]
    exact W.add_mem (W.smul_mem _ hu) (W.smul_mem _ hp)
  exact (zorn_tangent_pair_restriction_lower hun hp0 hpn hup).trans
    ((restriction_rank_le_subspaceSupport d _).trans
      (Finset.card_le_card (subspaceSupport_mono d.a hle)))

variable [CharP F 2]

/-- A two-space is totally singular, contains a tangent pair, or is polar-regular. -/
theorem zorn_two_space_trichotomy [IsAlgClosed F] {W : Submodule F (Vec 8 F)}
    (hW : finrank F W = 2) :
    TotallySingular W ∨
      (∃ u ∈ W, ∃ p ∈ W, zornNorm u ≠ 0 ∧ p ≠ 0 ∧ zornNorm p = 0 ∧ zornPolar u p = 0) ∨
      ZornPolarRegular W := by
  by_cases hreg : ∃ x ∈ W, ∃ y ∈ W, zornPolar x y ≠ 0
  · right; right
    obtain ⟨x, hx, y, hy, hxy⟩ := hreg
    obtain ⟨u0, hu0, u1, hu1, hind, hspan⟩ := exists_pair_basis hW
    intro v hv hv0
    obtain ⟨a, b, rfl⟩ := hspan v hv
    -- the polar form on the pencil is a nonzero alternating form
    have hx' := hspan x hx
    have hy' := hspan y hy
    obtain ⟨a1, b1, rfl⟩ := hx'
    obtain ⟨a2, b2, rfl⟩ := hy'
    have h01 : zornPolar u0 u1 ≠ 0 := by
      intro h0
      apply hxy
      simp only [zornPolar_add_left, zornPolar_add_right, zornPolar_smul_left,
        zornPolar_smul_right, zornPolar_alternating, zornPolar_symm u1 u0, h0]
      ring
    have hab : a ≠ 0 ∨ b ≠ 0 := by
      by_contra! h
      apply hv0
      rw [h.1, h.2, zero_smul, zero_smul, add_zero]
    rcases hab with ha | hb
    · refine ⟨(a * zornPolar u0 u1)⁻¹ • u1, W.smul_mem _ hu1, ?_⟩
      simp only [zornPolar_smul_right, zornPolar_add_left, zornPolar_smul_left,
        zornPolar_alternating]
      field_simp
      ring
    · refine ⟨(b * zornPolar u1 u0)⁻¹ • u0, W.smul_mem _ hu0, ?_⟩
      have h10 : zornPolar u1 u0 ≠ 0 := by rwa [zornPolar_symm]
      simp only [zornPolar_smul_right, zornPolar_add_left, zornPolar_smul_left,
        zornPolar_alternating]
      field_simp
      ring
  · push Not at hreg
    by_cases hsing : TotallySingular W
    · exact Or.inl hsing
    · right; left
      simp only [TotallySingular, not_forall] at hsing
      obtain ⟨u, hu, hun⟩ := hsing
      obtain ⟨w, hw, hwu⟩ : ∃ w ∈ W, ∀ s : F, w ≠ s • u := by
        by_contra! h
        have hu0 : u ≠ 0 := fun h0 => hun (by rw [h0]; simp [zornNorm])
        have := finrank_le_one_of_line (W := W) (v := u) (fun w hw => by
          obtain ⟨s, hs⟩ := h w hw
          exact ⟨s, hs⟩)
        omega
      obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (-(zornNorm w) / zornNorm u)
        (by norm_num : 0 < 2)
      refine ⟨u, hu, s • u + w, W.add_mem (W.smul_mem s hu) hw, hun, ?_, ?_, ?_⟩
      · intro h0
        apply hwu (-s)
        rw [neg_smul, eq_neg_iff_add_eq_zero, add_comm]
        exact h0
      · rw [zornNorm_add, zornNorm_smul, zornPolar_smul_left, hreg u hu w hw, hs]
        field_simp
        ring
      · rw [zornPolar_add_right, zornPolar_smul_right, zornPolar_alternating, hreg u hu w hw]
        ring

variable [IsAlgClosed F] (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)

/-- Every eight first coefficient vectors span at least seven dimensions. -/
theorem zorn_eight_first_rank_ge_seven (hS : ZornSixWise d) (hN : ZornNoTenFlat d)
    (L : Finset (Fin 18)) (hL : L.card = 8) : 7 ≤ finrank F (labelSpan (F := F) d.a L) := by
  classical
  by_contra hlt
  have h6 := six_le_finrank_labelSpan d.a (fun I hI => (hS I hI).1) (S := L) (by omega)
  let P := labelKernel d.a L
  have hP : finrank F P = 2 := by
    have := labelKernel_finrank d.a L
    change finrank F (labelKernel d.a L) = 2
    omega
  have hEc : (Finset.univ \ L).card = 10 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hL]
  have hsupp : subspaceSupport d.a P ⊆ Finset.univ \ L := subspaceSupport_labelKernel_subset d.a L
  have hsupp10 : (subspaceSupport d.a P).card ≤ 10 := by
    have := Finset.card_le_card hsupp
    omega
  rcases zorn_two_space_trichotomy hP with hsing | ⟨u, hu, p, hp, hun, hp0, hpn, hup⟩ | hreg
  · exact zorn_no_sparse_singular_pencil d hS hN P hP hsing hsupp10
  · have := zorn_tangent_support_lower d P hu hp hun hp0 hpn hup
    omega
  · obtain ⟨u, hu, hun⟩ := zorn_exists_anisotropic hreg (by omega)
    obtain ⟨p1, hp1, p2, hp2, hp1n, hp2n, hp12⟩ := zorn_exists_hyperbolic_pair hreg (by omega)
    have hp10 : p1 ≠ 0 := fun h => by rw [h] at hp12; simp [zornPolar] at hp12
    have hp20 : p2 ≠ 0 := fun h => by rw [h] at hp12; simp [zornPolar] at hp12
    have hact (p : Vec 8 F) (hp : p ∈ P) : (activeLabels d p).card ≤ 10 :=
      (Finset.card_le_card (activeVectorLabels_subset_support d.a hp)).trans hsupp10
    -- one null ray uses all ten labels outside L
    obtain ⟨p, hp, hp0, hpn, hp10'⟩ : ∃ p ∈ P, p ≠ 0 ∧ zornNorm p = 0 ∧
        (activeLabels d p).card = 10 := by
      rcases zorn_null_first_card_four_or_ten d hS hN hp10 hp1n (hact p1 hp1) with h1 | h1
      · rcases zorn_null_first_card_four_or_ten d hS hN hp20 hp2n (hact p2 hp2) with h2 | h2
        · exfalso
          obtain ⟨s, hs⟩ := zorn_first_four_active_unique d hN hp10 h1 h2
          rw [hs, zornPolar_smul_right, zornPolar_alternating, mul_zero] at hp12
          exact zero_ne_one hp12
        · exact ⟨p2, hp2, hp20, hp2n, h2⟩
      · exact ⟨p1, hp1, hp10, hp1n, h1⟩
    have hactL : activeLabels d p = Finset.univ \ L :=
      Finset.eq_of_subset_of_card_le
        ((activeVectorLabels_subset_support d.a hp).trans hsupp) (by omega)
    have hsum := zorn_null_opposing_rank_sum d hp0 hpn
    have hc7 := seven_le_finrank_of_noTenFlat d.c (fun T hT => (hN T hT).2.2)
      (S := activeLabels d p) (by omega)
    have hb7 : finrank F (labelSpan (F := F) d.b (activeLabels d p)) ≤ 7 := by omega
    have hk := labelKernel_finrank d.b (activeLabels d p)
    obtain ⟨y, hy, hy0⟩ : ∃ y ∈ labelKernel d.b (activeLabels d p), y ≠ 0 :=
      Submodule.exists_mem_ne_zero_of_ne_bot (by
        intro h
        rw [h, finrank_bot] at hk
        omega)
    apply hun
    apply zornNorm_eq_zero_of_mul_eq_zero_left hy0
    rw [zorn_eq_sum_smul d]
    apply Finset.sum_eq_zero
    intro t _
    by_cases ht : t ∈ L
    · rw [(mem_labelKernel _ _ _).mp hu t ht, zero_mul, zero_smul]
    · have ht' : t ∈ activeLabels d p := by rw [hactL]; simp [ht]
      rw [(mem_labelKernel _ _ _).mp hy t ht', mul_zero, zero_smul]

theorem zorn_eight_second_rank_ge_seven (hS : ZornSixWise d) (hN : ZornNoTenFlat d)
    (L : Finset (Fin 18)) (hL : L.card = 8) : 7 ≤ finrank F (labelSpan (F := F) d.b L) := by
  have h := zorn_eight_first_rank_ge_seven (zornCycle (zornCycle d)) hS.cycle.cycle hN.cycle.cycle
    L hL
  rwa [show (zornCycle (zornCycle d)).a = d.b from funext (zornCycle_cycle_a d)] at h

theorem zorn_eight_third_rank_ge_seven (hS : ZornSixWise d) (hN : ZornNoTenFlat d)
    (L : Finset (Fin 18)) (hL : L.card = 8) : 7 ≤ finrank F (labelSpan (F := F) d.c L) := by
  have h := zorn_eight_first_rank_ge_seven (zornCycle d) hS.cycle hN.cycle L hL
  rwa [finrank_labelSpan_of_dot d.c _ zornOutputCycleInputEquiv (zornCycle_dot_a d)] at h

omit [CharP F 2] [IsAlgClosed F] in
/-- A label set of rank at most six has at most seven labels. -/
theorem card_le_seven_of_rank_le_six (v : Fin 18 → Vec 8 F)
    (hv : ∀ L : Finset (Fin 18), L.card = 8 → 7 ≤ finrank F (labelSpan (F := F) v L))
    {T : Finset (Fin 18)} (hT : finrank F (labelSpan (F := F) v T) ≤ 6) : T.card ≤ 7 := by
  by_contra h
  obtain ⟨L, hLT, hL⟩ := Finset.exists_subset_card_eq (show 8 ≤ T.card by omega)
  have := hv L hL
  have := Submodule.finrank_mono (labelSpan_mono (F := F) v hLT)
  omega

/-- At a ten-active null first input the opposing annihilators are four-active inputs whose
supports avoid the ten active labels. -/
theorem zorn_ten_active_first_opposing_shorts (hS : ZornSixWise d) (hN : ZornNoTenFlat d)
    {x : Vec 8 F} (hx : x ≠ 0) (hq : zornNorm x = 0) (h10 : (activeLabels d x).card = 10) :
    (∃ y : Vec 8 F, y ≠ 0 ∧ (activeVectorLabels d.b y).card = 4 ∧
      Disjoint (activeLabels d x) (activeVectorLabels d.b y)) ∧
    (∃ z : Vec 8 F, z ≠ 0 ∧ (activeVectorLabels d.c z).card = 4 ∧
      Disjoint (activeLabels d x) (activeVectorLabels d.c z)) := by
  classical
  have hsum := zorn_null_opposing_rank_sum d hx hq
  have hb7 := seven_le_finrank_of_noTenFlat d.b (fun T hT => (hN T hT).2.1)
    (S := activeLabels d x) (by omega)
  have hc7 := seven_le_finrank_of_noTenFlat d.c (fun T hT => (hN T hT).2.2)
    (S := activeLabels d x) (by omega)
  have hcomp : (Finset.univ \ activeLabels d x).card = 8 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, h10]
  constructor
  · have hk := labelKernel_finrank d.b (activeLabels d x)
    obtain ⟨y, hy, hy0⟩ : ∃ y ∈ labelKernel d.b (activeLabels d x), y ≠ 0 :=
      Submodule.exists_mem_ne_zero_of_ne_bot (by
        intro h
        rw [h, finrank_bot] at hk
        omega)
    have hdis := second_support_disjoint d x y hy
    have hyq := active_second_kernel_totallySingular d hx y hy
    have hle : (activeVectorLabels d.b y).card ≤ 8 := by
      have := Finset.card_le_card (Finset.subset_sdiff.mpr ⟨Finset.subset_univ _, hdis.symm⟩)
      omega
    refine ⟨y, hy0, ?_, hdis⟩
    rcases zorn_null_second_card_four_or_ten d hS hN hy0 hyq (by omega) with h | h
    · exact h
    · omega
  · have hk := labelKernel_finrank d.c (activeLabels d x)
    obtain ⟨z, hz, hz0⟩ : ∃ z ∈ labelKernel d.c (activeLabels d x), z ≠ 0 :=
      Submodule.exists_mem_ne_zero_of_ne_bot (by
        intro h
        rw [h, finrank_bot] at hk
        omega)
    have hdis : Disjoint (activeLabels d x) (activeVectorLabels d.c z) :=
      Finset.disjoint_left.2 fun i hi hj =>
        (mem_activeVectorLabels _ _ _).1 hj ((mem_labelKernel _ _ _).1 hz i hi)
    have hzq : zornNorm z = 0 := by
      apply zornNorm_eq_zero_of_first_output hx
      intro w
      rw [zorn_dot_expand d]
      apply Finset.sum_eq_zero
      intro t _
      by_cases ht : t ∈ activeLabels d x
      · rw [(mem_labelKernel _ _ _).mp hz t ht, mul_zero]
      · rw [show dot (d.a t) x = 0 by simpa [mem_activeLabels] using ht, zero_mul, zero_mul]
    have hle : (activeVectorLabels d.c z).card ≤ 8 := by
      have := Finset.card_le_card (Finset.subset_sdiff.mpr ⟨Finset.subset_univ _, hdis.symm⟩)
      omega
    refine ⟨z, hz0, ?_, hdis⟩
    rcases zorn_null_third_card_four_or_ten d hS hN hz0 hzq (by omega) with h | h
    · exact h
    · omega

end SixWiseFlat

end OctonionRank
