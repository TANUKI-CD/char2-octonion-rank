import OctonionRank.LowerBound.SingularThreeTwelveWideKernels

/-! The extra-killing pencils `K = ker b_O ⊆ P` and `K' = ker c_O ⊆ P'` of an eleven-label
canonical restriction. They have dimension at least two, every nonzero element is active on at
least six local labels and on no extra label, and two elements of `K` and `K'` both supported on
the same six local labels cannot exist. -/

set_option linter.unusedSectionVars false

namespace OctonionRank

open Module

variable {F : Type*} [Field F] [CharP F 2]

section Canonical

variable (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)

theorem stt_K_le_scalarBlock (h11 : (canonicalLocal d).card = 11) :
    labelKernel d.b (canonicalExtras d) ≤ sttScalarBlock := by
  intro y hy
  have h7 (x : Vec 8 F) : zorn x y 7 = 0 := by
    rw [stt_seven_extras d h11]
    apply Finset.sum_eq_zero
    intro t _
    rw [(mem_labelKernel _ _ _).mp hy t.1 t.2]; ring
  intro j hj
  have a1 := h7 (Pi.single 4 1); have a2 := h7 (Pi.single 5 1)
  have a3 := h7 (Pi.single 6 1); have a7 := h7 (Pi.single 7 1)
  simp [stt_zorn_apply_seven] at a1 a2 a3 a7
  fin_cases hj <;> simp_all

theorem stt_K'_le_vectorCoBlock (h11 : (canonicalLocal d).card = 11) :
    labelKernel d.c (canonicalExtras d) ≤ sttVectorCoBlock := by
  intro ζ hζ
  have hA (x : Vec 8 F) : dot (zorn x (Pi.single 6 1)) ζ = 0 := by
    rw [stt_zorn_contraction_expand d]
    apply Finset.sum_eq_zero
    intro t _
    by_cases ht : t ∈ canonicalLocal d
    · rw [stt_local_b_e6 d h11 t ht]; ring
    · rw [(mem_labelKernel _ _ _).mp hζ t (mem_canonicalExtras_of_not_local d ht)]; ring
  intro j hj
  have a0 := hA (Pi.single 3 1); have a1 := hA (Pi.single 5 1)
  have a2 := hA (Pi.single 4 1); have a6 := hA (Pi.single 7 1)
  simp [stt_zorn_right_e6, dot, Fin.sum_univ_succ] at a0 a1 a2 a6
  fin_cases hj <;> simp_all

theorem stt_finrank_K_ge [IsAlgClosed F] (h11 : (canonicalLocal d).card = 11) :
    2 ≤ finrank F (labelKernel d.b (canonicalExtras d)) := by
  have h := labelKernel_finrank d.b (canonicalExtras d)
  have := stt_extras_b_rank_le_six d h11
  omega

theorem stt_finrank_K'_ge [IsAlgClosed F] (h11 : (canonicalLocal d).card = 11) :
    2 ≤ finrank F (labelKernel d.c (canonicalExtras d)) := by
  have h := labelKernel_finrank d.c (canonicalExtras d)
  have := stt_extras_c_rank_le_six d h11
  omega

/-- A subspace of dimension at least three inside a four-dimensional space meets a subspace of
dimension at least two of it. -/
theorem stt_exists_mem_inf {Y K P : Submodule F (Vec 8 F)} (hY : 3 ≤ finrank F Y)
    (hK : 2 ≤ finrank F K) (hYP : Y ≤ P) (hKP : K ≤ P) (hP : finrank F P = 4) :
    ∃ y ∈ Y, y ∈ K ∧ y ≠ 0 := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq Y K
  have h2 := Submodule.finrank_mono (sup_le hYP hKP)
  obtain ⟨y, hy⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := F) (M := (Y ⊓ K : Submodule F _))).mp
    (by omega)
  exact ⟨y.1, y.2.1, y.2.2, fun h => hy (Subtype.ext h)⟩

theorem stt_K_active_subset {y : Vec 8 F} (hy : y ∈ labelKernel d.b (canonicalExtras d)) :
    activeVectorLabels d.b y ⊆ canonicalLocal d := by
  intro t ht
  by_contra hl
  exact (mem_activeVectorLabels _ _ _).mp ht
    ((mem_labelKernel _ _ _).mp hy t (mem_canonicalExtras_of_not_local d hl))

theorem stt_K'_active_subset {ζ : Vec 8 F} (hζ : ζ ∈ labelKernel d.c (canonicalExtras d)) :
    activeVectorLabels d.c ζ ⊆ canonicalLocal d := by
  intro t ht
  by_contra hl
  exact (mem_activeVectorLabels _ _ _).mp ht
    ((mem_labelKernel _ _ _).mp hζ t (mem_canonicalExtras_of_not_local d hl))

/-- Nonzero elements of `K` have at least six active labels. -/
theorem stt_K_activity [IsAlgClosed F] (h11 : (canonicalLocal d).card = 11) {y : Vec 8 F}
    (hy : y ∈ labelKernel d.b (canonicalExtras d)) (hy0 : y ≠ 0) :
    6 ≤ (activeVectorLabels d.b y).card := by
  have hP := stt_K_le_scalarBlock d h11 hy
  have hn := scalarBlock_null hP
  obtain ⟨h4, h5⟩ := stt_second_null_activity d hy0 hn
  by_contra hlt
  have hc4 : (activeVectorLabels d.b y).card = 4 := by omega
  let S : Submodule F (Vec 8 F) :=
    canonicalSingularThreeSpace ⊓ LinearMap.ker ((LinearMap.proj 0).comp (sttZornRight y))
  have hS2 : 2 ≤ finrank F S := by
    have := finrank_inf_ker_ge (canonicalSingularThreeSpace (F := F))
      ((LinearMap.proj 0).comp (sttZornRight y))
    rw [canonicalSingularThreeSpace_finrank] at this
    dsimp only [S]; omega
  apply stt_canonical_plane_killed d (by omega) (activeVectorLabels d.b y) (stt_K_active_subset d hy)
    (by omega) S (fun x hx => hx.1) hS2
  intro x hx
  rw [stt_second_null_four_active_kernel d hy0 hn hc4]
  have hU2 : x ∈ (sttUTwo : Submodule F (Vec 8 F)) := by
    obtain ⟨h3, h4, h5, h6, h7⟩ := (mem_canonicalSingularThreeSpace x).mp hx.1
    intro j hj
    fin_cases hj <;> assumption
  rw [zorn_uTwo_scalarBlock hU2 hP]
  have h0 := hx.2
  simp only [SetLike.mem_coe, LinearMap.mem_ker] at h0
  change zorn x y 0 = 0 at h0
  rw [h0]; simp

/-- Nonzero elements of `K'` have at least six active labels. -/
theorem stt_K'_activity [IsAlgClosed F] (h11 : (canonicalLocal d).card = 11) {ζ : Vec 8 F}
    (hζ : ζ ∈ labelKernel d.c (canonicalExtras d)) (hζ0 : ζ ≠ 0) :
    6 ≤ (activeVectorLabels d.c ζ).card := by
  have hP := stt_K'_le_vectorCoBlock d h11 hζ
  have hn := vectorCoBlock_null hP
  obtain ⟨h4, h5⟩ := stt_output_null_activity d hζ0 hn
  by_contra hlt
  have hc4 : (activeVectorLabels d.c ζ).card = 4 := by omega
  set c := zornConjugate (polarDualCoordinates ζ) with hcdef
  let S : Submodule F (Vec 8 F) :=
    canonicalSingularThreeSpace ⊓ LinearMap.ker ((LinearMap.proj 6).comp (zornLeft c))
  have hS2 : 2 ≤ finrank F S := by
    have := finrank_inf_ker_ge (canonicalSingularThreeSpace (F := F))
      ((LinearMap.proj 6).comp (zornLeft c))
    rw [canonicalSingularThreeSpace_finrank] at this
    dsimp only [S]; omega
  apply stt_canonical_plane_killed d (by omega) (activeVectorLabels d.c ζ) (stt_K'_active_subset d hζ)
    (by omega) S (fun x hx => hx.1) hS2
  intro x hx
  rw [stt_output_null_four_active_kernel d hζ0 hn hc4]
  have hU1 : x ∈ (sttUOne : Submodule F (Vec 8 F)) := by
    obtain ⟨h3, h4, h5, h6, h7⟩ := (mem_canonicalSingularThreeSpace x).mp hx.1
    intro j hj
    fin_cases hj <;> assumption
  rw [zorn_partner_uOne hP hU1]
  have h0 := hx.2
  simp only [SetLike.mem_coe, LinearMap.mem_ker] at h0
  change zorn c x 6 = 0 at h0
  rw [← hcdef, h0]; simp

/-- Two elements of `K` and `K'` supported on the same six local labels are impossible. -/
theorem stt_pencils_six_obstruction [IsAlgClosed F] (h11 : (canonicalLocal d).card = 11)
    (S : Finset (Fin 18)) (hS : S ⊆ canonicalLocal d) (hS6 : S.card = 6)
    {y ζ : Vec 8 F} (hy : y ∈ labelKernel d.b (canonicalExtras d)) (hy0 : y ≠ 0)
    (hyS : activeVectorLabels d.b y ⊆ S)
    (hζ : ζ ∈ labelKernel d.c (canonicalExtras d)) (hζ0 : ζ ≠ 0)
    (hζS : activeVectorLabels d.c ζ ⊆ S) : False := by
  have hyP := stt_K_le_scalarBlock d h11 hy
  have hζP := stt_K'_le_vectorCoBlock d h11 hζ
  have hact : activeVectorLabels d.b y = S :=
    Finset.eq_of_subset_of_card_le hyS (by rw [hS6]; exact stt_K_activity d h11 hy hy0)
  have hspan := stt_second_null_six_active_first_span d hy0 (scalarBlock_null hyP)
    (by rw [hact]; exact hS6)
  rw [hact] at hspan
  have hU3 : 3 ≤ finrank F (labelKernel d.a S) := by
    have := labelKernel_finrank d.a S
    omega
  apply stt_kernel_intersection_obstruction d (by omega) S hS (by omega) hyP hy0 hζP hζ0
    (labelKernel d.a S) hU3 le_rfl
  · intro x hx
    rw [← eval_zornTensor, stt_eval_sum_smul _ d]
    apply Finset.sum_eq_zero
    intro t _
    by_cases ht : t ∈ S
    · rw [(mem_labelKernel _ _ _).mp hx t ht]; simp
    · have : dot (d.b t) y = 0 := by
        by_contra hne
        exact ht (hact ▸ (mem_activeVectorLabels _ _ _).mpr hne)
      rw [this]; simp
  · intro x hx
    apply stt_output_labelKernel_mul d ζ x
    rw [mem_labelKernel] at hx ⊢
    exact fun t ht => hx t (hζS ht)

end Canonical

end OctonionRank
