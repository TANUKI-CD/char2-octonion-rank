import OctonionRank.LowerBound.SingularThreeTwelveWideGroups

/-! Gale losses of the groups of an eleven-label canonical restriction. The second-input loss of a
group is seven minus the rank of the second factors of the other local labels, and similarly on the
output side. Sylvester's inequality at a generic point of a group line gives
`|J| ≤ lossB J + lossC J + 1`. At most seven local labels vanish at a nonzero point, so at most
seven pole lines pass through it. -/

set_option linter.unusedSectionVars false

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

theorem stt_labelKernel_anti {ι : Type*} {n : ℕ} (v : ι → Vec n F) {S T : Finset ι} (h : S ⊆ T) :
    labelKernel v T ≤ labelKernel v S := by
  intro x hx
  rw [mem_labelKernel] at hx ⊢
  exact fun i hi => hx i (h hi)

theorem stt_finrank_le_one_of_le_span {U : Submodule F (Vec 8 F)} {e : Vec 8 F} (he : e ≠ 0)
    (h : U ≤ Submodule.span F {e}) : finrank F U ≤ 1 :=
  (Submodule.finrank_mono h).trans (finrank_span_singleton he).le

section Canonical

variable (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) [CharP F 2]

theorem stt_finrank_localKernel_b (h11 : (canonicalLocal d).card = 11) :
    finrank F (labelKernel d.b (canonicalLocal d)) = 1 := by
  apply le_antisymm
  · apply stt_finrank_le_one_of_le_span e6_ne_zero
    intro y hy
    have hy' := canonical_right_annihilator y (fun x hx => by
      rw [← eval_zornTensor, stt_eval_sum_smul _ d]
      apply Finset.sum_eq_zero
      intro t _
      by_cases ht : t ∈ canonicalLocal d
      · rw [(mem_labelKernel _ _ _).mp hy t ht]; simp
      · have : dot (d.a t) x = 0 := by
          by_contra hne; exact ht ((mem_subspaceSupport _ _ _).mpr ⟨x, hx, hne⟩)
        rw [this]; simp)
    rw [hy']
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · rw [Nat.one_le_iff_ne_zero]
    intro h0
    rw [Submodule.finrank_eq_zero] at h0
    have : (Pi.single 6 1 : Vec 8 F) ∈ labelKernel d.b (canonicalLocal d) :=
      (mem_labelKernel _ _ _).mpr (stt_local_b_e6 d h11)
    rw [h0] at this
    exact e6_ne_zero ((Submodule.mem_bot F).mp this)

theorem stt_finrank_localKernel_c (h11 : (canonicalLocal d).card = 11) :
    finrank F (labelKernel d.c (canonicalLocal d)) = 1 := by
  apply le_antisymm
  · apply stt_finrank_le_one_of_le_span e7_ne_zero
    intro ζ hζ
    have hζ' := canonical_output_annihilator ζ (fun x hx y => by
      rw [stt_zorn_contraction_expand d]
      apply Finset.sum_eq_zero
      intro t _
      by_cases ht : t ∈ canonicalLocal d
      · rw [(mem_labelKernel _ _ _).mp hζ t ht]; ring
      · have : dot (d.a t) x = 0 := by
          by_contra hne; exact ht ((mem_subspaceSupport _ _ _).mpr ⟨x, hx, hne⟩)
        rw [this]; ring)
    rw [hζ']
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · rw [Nat.one_le_iff_ne_zero]
    intro h0
    rw [Submodule.finrank_eq_zero] at h0
    have : (Pi.single 7 1 : Vec 8 F) ∈ labelKernel d.c (canonicalLocal d) :=
      (mem_labelKernel _ _ _).mpr (fun i hi => by rw [stt_dot_single_right]; exact stt_local_c7 d h11 i hi)
    rw [h0] at this
    exact e7_ne_zero ((Submodule.mem_bot F).mp this)

theorem outputEvaluation_localOutput_apply (ζ : Vec 8 F) (i : canonicalLocal d) :
    outputEvaluation (localOutput d) ζ i = dot (d.c i.1) ζ := by
  change dot (localOutput d (Pi.single i 1)) ζ = _
  rw [localOutput_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · simp

theorem stt_lossB_formula (h11 : (canonicalLocal d).card = 11) (J : Finset (canonicalLocal d)) :
    galeLossB (localSecond d) J +
      finrank F (labelSpan (F := F) d.b (canonicalLocal d \ sttLabels d J)) = 7 := by
  classical
  set N := labelKernel d.b (canonicalLocal d \ sttLabels d J)
  have hker : LinearMap.ker (localSecond d) ≤ N := by
    rw [localSecond_ker]; exact stt_labelKernel_anti _ Finset.sdiff_subset
  have hmap : N.map (localSecond d) = LinearMap.range (localSecond d) ⊓ labelSupported J := by
    ext v
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨⟨y, rfl⟩, fun i hi => ?_⟩
      rw [localSecond_apply]
      exact (mem_labelKernel _ _ _).mp hy i.1 (Finset.mem_sdiff.mpr ⟨i.2, fun h =>
        hi (by obtain ⟨_, hm⟩ := (mem_sttLabels d J i.1).mp h; exact hm)⟩)
    · rintro ⟨⟨y, rfl⟩, hsupp⟩
      refine ⟨y, (mem_labelKernel _ _ _).mpr (fun t ht => ?_), rfl⟩
      obtain ⟨htI, htJ⟩ := Finset.mem_sdiff.mp ht
      have := hsupp ⟨t, htI⟩ (fun h => htJ ((mem_sttLabels d J t).mpr ⟨htI, h⟩))
      rwa [localSecond_apply] at this
  have h := stt_finrank_map_add_ker (localSecond d) N hker
  rw [localSecond_ker, stt_finrank_localKernel_b d h11] at h
  have hN := labelKernel_finrank d.b (canonicalLocal d \ sttLabels d J)
  have hl : galeLossB (localSecond d) J = finrank F (N.map (localSecond d)) := by
    unfold galeLossB; rw [hmap]
  rw [hl]
  change finrank F N + _ = 8 at hN
  omega

theorem outputEvaluation_localOutput_ker :
    LinearMap.ker (outputEvaluation (localOutput d)) = labelKernel d.c (canonicalLocal d) := by
  ext ζ
  rw [LinearMap.mem_ker, mem_labelKernel]
  constructor
  · intro h i hi
    have := congrFun h ⟨i, hi⟩
    rwa [outputEvaluation_localOutput_apply] at this
  · intro h
    funext i
    rw [outputEvaluation_localOutput_apply]
    exact h i.1 i.2

theorem stt_lossC_formula (h11 : (canonicalLocal d).card = 11) (J : Finset (canonicalLocal d)) :
    galeLossC (localOutput d) J +
      finrank F (labelSpan (F := F) d.c (canonicalLocal d \ sttLabels d J)) = 7 := by
  classical
  set N := labelKernel d.c (canonicalLocal d \ sttLabels d J)
  have hker : LinearMap.ker (outputEvaluation (localOutput d)) ≤ N := by
    rw [outputEvaluation_localOutput_ker]; exact stt_labelKernel_anti _ Finset.sdiff_subset
  have hmap : N.map (outputEvaluation (localOutput d)) =
      LinearMap.range (outputEvaluation (localOutput d)) ⊓ labelSupported J := by
    ext v
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨⟨y, rfl⟩, fun i hi => ?_⟩
      rw [outputEvaluation_localOutput_apply]
      exact (mem_labelKernel _ _ _).mp hy i.1 (Finset.mem_sdiff.mpr ⟨i.2, fun h =>
        hi (by obtain ⟨_, hm⟩ := (mem_sttLabels d J i.1).mp h; exact hm)⟩)
    · rintro ⟨⟨y, rfl⟩, hsupp⟩
      refine ⟨y, (mem_labelKernel _ _ _).mpr (fun t ht => ?_), rfl⟩
      obtain ⟨htI, htJ⟩ := Finset.mem_sdiff.mp ht
      have := hsupp ⟨t, htI⟩ (fun h => htJ ((mem_sttLabels d J t).mpr ⟨htI, h⟩))
      rwa [outputEvaluation_localOutput_apply] at this
  have h := stt_finrank_map_add_ker (outputEvaluation (localOutput d)) N hker
  rw [outputEvaluation_localOutput_ker, stt_finrank_localKernel_c d h11] at h
  have hN := labelKernel_finrank d.c (canonicalLocal d \ sttLabels d J)
  have hl : galeLossC (localOutput d) J = finrank F (N.map (outputEvaluation (localOutput d))) := by
    unfold galeLossC; rw [hmap]
  rw [hl]
  change finrank F N + _ = 8 at hN
  omega

/-- A nonzero point of the plane on which exactly the labels of one group vanish. -/
theorem stt_generic_group_point [Infinite F] {J : Finset (canonicalLocal d)}
    (hJ : J ∈ formGroups (localForm d)) :
    ∃ x : Vec 3 F, x ≠ 0 ∧ ∀ i : canonicalLocal d, localForm d i x = 0 ↔ i ∈ J := by
  classical
  have hα := localForm_ne_zero d
  let κ := {K // K ∈ formGroups (localForm d)}
  let rep (K : κ) : canonicalLocal d := (exists_rep_of_mem_formGroups K.2).choose
  have hrep (K : κ) : K.1 = formGroup (localForm d) (rep K) :=
    (exists_rep_of_mem_formGroups K.2).choose_spec
  have hrepmem (K : κ) : rep K ∈ K.1 := by rw [hrep K]; exact self_mem_formGroup _ _
  have hSep : ∀ K L : κ, K ≠ L → ∀ s : F, localForm d (rep K) ≠ s • localForm d (rep L) := by
    intro K L hKL s hs
    apply hKL
    apply Subtype.ext
    have hmem : rep K ∈ L.1 := by
      rw [hrep L]; exact (mem_formGroup_iff _ _ _).mpr ⟨s, hs⟩
    rw [hrep K]
    exact (mem_group_iff hα L.2 (rep K)).mp hmem
  obtain ⟨x, hx0, hx⟩ := generic_kernel_point_avoiding_other_linear_forms
    (show 2 ≤ finrank F (Vec 3 F) by simp) (fun K : κ => localForm d (rep K))
    (fun K => hα _) hSep ⟨J, hJ⟩
  refine ⟨x, hx0, fun i => ?_⟩
  let G : κ := ⟨formGroup (localForm d) i, formGroup_mem_formGroups i⟩
  obtain ⟨s, hs0, hs⟩ := proportional_of_mem_group hα G.2 (hrepmem G) (self_mem_formGroup _ i)
  rw [hs, LinearMap.smul_apply, smul_eq_mul, mul_eq_zero, or_iff_right hs0, hx G]
  rw [mem_group_iff hα hJ i]
  constructor
  · intro h; exact congrArg Subtype.val h
  · intro h; exact Subtype.ext h

open Classical in
theorem stt_active_at_canonical (v : Vec 3 F) :
    activeLabels d ((canonicalSingularThree : Matrix (Fin 8) (Fin 3) F).mulVec v) =
      (canonicalLocal d).filter (fun t => ∀ h : t ∈ canonicalLocal d, localForm d ⟨t, h⟩ v ≠ 0) := by
  ext t
  rw [mem_activeLabels, Finset.mem_filter]
  constructor
  · intro hne
    exact ⟨(mem_subspaceSupport _ _ _).mpr ⟨_, stt_canonical_mem v, hne⟩, fun _ => hne⟩
  · rintro ⟨h, hne⟩; exact hne h

/-- Sylvester's inequality at a generic point of a group line. -/
theorem stt_group_sylvester [Infinite F] (h11 : (canonicalLocal d).card = 11)
    {J : Finset (canonicalLocal d)} (hJ : J ∈ formGroups (localForm d)) :
    J.card ≤ galeLossB (localSecond d) J + galeLossC (localOutput d) J + 1 := by
  classical
  obtain ⟨x, hx0, hx⟩ := stt_generic_group_point d hJ
  set X := (canonicalSingularThree : Matrix (Fin 8) (Fin 3) F).mulVec x
  have hX0 : X ≠ 0 := by
    intro h
    apply hx0
    apply stt_canonical_injective
    change X = (canonicalSingularThree : Matrix (Fin 8) (Fin 3) F).mulVec 0
    rw [h, Matrix.mulVec_zero]
  have hXn : zornNorm X = 0 := canonicalSingularThreeSpace_totallySingular X (stt_canonical_mem x)
  have hAct : activeLabels d X = canonicalLocal d \ sttLabels d J := by
    rw [stt_active_at_canonical]
    ext t
    simp only [Finset.mem_filter, Finset.mem_sdiff, mem_sttLabels]
    constructor
    · rintro ⟨h, hne⟩
      exact ⟨h, fun ⟨h', hm⟩ => hne h ((hx ⟨t, h⟩).mpr hm)⟩
    · rintro ⟨h, hn⟩
      exact ⟨h, fun h' heq => hn ⟨h', (hx ⟨t, h'⟩).mp heq⟩⟩
  have hrk := firstSlice_active_rank_lower d X
  rw [firstSlice_zorn_rank_at_null hX0 hXn, outputColumns_rank, inputRows_rank, hAct] at hrk
  have hB := stt_lossB_formula d h11 J
  have hC := stt_lossC_formula d h11 J
  have hcard : (canonicalLocal d \ sttLabels d J).card = 11 - J.card := by
    rw [Finset.card_sdiff_of_subset (sttLabels_subset d J), card_sttLabels, h11]
  have hJ3 := group_card_le_three d h11 hJ
  omega

open Classical in
/-- At most seven local labels vanish at a nonzero point of the plane. -/
theorem stt_vanishing_le_seven (h11 : (canonicalLocal d).card = 11) {x : Vec 3 F} (hx : x ≠ 0) :
    (Finset.univ.filter (fun i : canonicalLocal d => localForm d i x = 0)).card ≤ 7 := by
  classical
  set X := (canonicalSingularThree : Matrix (Fin 8) (Fin 3) F).mulVec x
  have hX0 : X ≠ 0 := by
    intro h
    apply hx
    apply stt_canonical_injective
    change X = (canonicalSingularThree : Matrix (Fin 8) (Fin 3) F).mulVec 0
    rw [h, Matrix.mulVec_zero]
  have h4 := zorn_nonzero_first_active_card_lower d hX0
  rw [stt_active_at_canonical] at h4
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (canonicalLocal d))) (fun i => localForm d i x = 0)
  rw [Finset.card_univ, Fintype.card_coe, h11] at hsplit
  have hle : ((canonicalLocal d).filter
      (fun t => ∀ h : t ∈ canonicalLocal d, localForm d ⟨t, h⟩ x ≠ 0)).card ≤
      (Finset.univ.filter (fun i : canonicalLocal d => ¬ localForm d i x = 0)).card := by
    rw [← Finset.card_map (Function.Embedding.subtype _)]
    apply Finset.card_le_card
    intro t ht
    obtain ⟨h, hne⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_map.mpr ⟨⟨t, h⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne h⟩, rfl⟩
  omega

end Canonical

end OctonionRank
