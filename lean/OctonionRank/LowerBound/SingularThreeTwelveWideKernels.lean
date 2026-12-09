import OctonionRank.LowerBound.SingularThreeTwelveWideGeometry

/-! The two extra-killing pencils of an eleven-label canonical restriction. Let `O` be the seven
labels inactive on `⟨e₀,e₁,e₂⟩`. Their second factors and their output factors each span at most
six dimensions, so `K = ker b_O` and `K' = ker c_O` have dimension at least two. They lie in the
scalar block and in the vector co-block, every nonzero element has at least six active labels,
and two such elements supported on the same six local labels are impossible. -/

set_option linter.unusedSectionVars false

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

section Canonical

variable (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)

/-- The labels inactive on the canonical three-space. -/
noncomputable abbrev canonicalExtras : Finset (Fin 18) := Finset.univ \ canonicalLocal d

theorem mem_canonicalExtras_of_not_local {t : Fin 18} (ht : t ∉ canonicalLocal d) :
    t ∈ canonicalExtras d := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ht⟩

theorem not_local_of_mem_canonicalExtras {t : Fin 18} (ht : t ∈ canonicalExtras d) :
    t ∉ canonicalLocal d := (Finset.mem_sdiff.mp ht).2

theorem canonicalExtras_card (h11 : (canonicalLocal d).card = 11) : (canonicalExtras d).card = 7 := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, h11]

variable [CharP F 2]

theorem stt_local_b_e6 (h11 : (canonicalLocal d).card = 11) :
    ∀ i ∈ canonicalLocal d, dot (d.b i) (Pi.single 6 1) = 0 :=
  zorn_eleven_label_second_radical d _ canonicalSingularThreeSpace_finrank
    canonicalSingularThreeSpace_totallySingular h11 _ (fun x hx => stt_zorn_canonical_mul_e6 x hx)

theorem stt_local_c7 (h11 : (canonicalLocal d).card = 11) :
    ∀ i ∈ canonicalLocal d, d.c i 7 = 0 := by
  intro i hi
  have h := zorn_eleven_label_output_radical d _ canonicalSingularThreeSpace_finrank
    canonicalSingularThreeSpace_totallySingular h11 (Pi.single 7 1)
    (fun x hx y => stt_zorn_canonical_seven x y hx) i hi
  rwa [stt_dot_single_left] at h

theorem stt_actB_e6_subset (h11 : (canonicalLocal d).card = 11) :
    activeVectorLabels d.b (Pi.single 6 1) ⊆ canonicalExtras d := by
  intro t ht
  apply mem_canonicalExtras_of_not_local
  intro hl
  exact (mem_activeVectorLabels _ _ _).mp ht (stt_local_b_e6 d h11 t hl)

theorem stt_actC_e7_subset (h11 : (canonicalLocal d).card = 11) :
    activeVectorLabels d.c (Pi.single 7 1) ⊆ canonicalExtras d := by
  intro t ht
  apply mem_canonicalExtras_of_not_local
  intro hl
  apply (mem_activeVectorLabels _ _ _).mp ht
  rw [stt_dot_single_right]
  exact stt_local_c7 d h11 t hl

theorem e6_ne_zero : (Pi.single 6 1 : Vec 8 F) ≠ 0 := by
  intro h; have := congrFun h 6; simp at this

theorem e7_ne_zero : (Pi.single 7 1 : Vec 8 F) ≠ 0 := by
  intro h; have := congrFun h 7; simp at this

theorem e6_null : zornNorm (Pi.single 6 1 : Vec 8 F) = 0 := by simp [zornNorm]

theorem e7_null : zornNorm (Pi.single 7 1 : Vec 8 F) = 0 := by simp [zornNorm]

theorem uOne_totallySingular : TotallySingular (sttUOne : Submodule F (Vec 8 F)) := by
  intro x hx
  have h3 := hx 3 (by decide); have h4 := hx 4 (by decide)
  have h5 := hx 5 (by decide); have h7 := hx 7 (by decide)
  simp [zornNorm, h3, h4, h5, h7]

theorem uTwo_totallySingular : TotallySingular (sttUTwo : Submodule F (Vec 8 F)) := by
  intro x hx
  have h4 := hx 4 (by decide); have h5 := hx 5 (by decide)
  have h6 := hx 6 (by decide); have h7 := hx 7 (by decide)
  simp [zornNorm, h4, h5, h6, h7]

theorem mem_uOne_iff (x : Vec 8 F) :
    x ∈ (sttUOne : Submodule F (Vec 8 F)) ↔ zorn x (Pi.single 6 1) = 0 := by
  rw [stt_zorn_right_e6]
  constructor
  · intro hx
    have h3 := hx 3 (by decide); have h4 := hx 4 (by decide)
    have h5 := hx 5 (by decide); have h7 := hx 7 (by decide)
    funext j; fin_cases j <;> simp [h3, h4, h5, h7]
  · intro h j hj
    have e0 := congrFun h 0; have e1 := congrFun h 1
    have e2 := congrFun h 2; have e6 := congrFun h 6
    simp at e0 e1 e2 e6
    fin_cases hj <;> simp_all

theorem mem_uTwo_iff (x : Vec 8 F) :
    x ∈ (sttUTwo : Submodule F (Vec 8 F)) ↔ ∀ y : Vec 8 F, zorn x y 7 = 0 := by
  constructor
  · intro hx y
    have h4 := hx 4 (by decide); have h5 := hx 5 (by decide)
    have h6 := hx 6 (by decide); have h7 := hx 7 (by decide)
    rw [stt_zorn_apply_seven, h4, h5, h6, h7]; ring
  · intro h j hj
    have a1 := h (Pi.single 1 1); have a2 := h (Pi.single 2 1)
    have a3 := h (Pi.single 3 1); have a7 := h (Pi.single 7 1)
    simp [stt_zorn_apply_seven] at a1 a2 a3 a7
    fin_cases hj <;> simp_all

theorem finrank_uOne : finrank F (sttUOne : Submodule F (Vec 8 F)) = 4 := by
  rw [finrank_sttCoordKernel]; rfl

theorem finrank_uTwo : finrank F (sttUTwo : Submodule F (Vec 8 F)) = 4 := by
  rw [finrank_sttCoordKernel]; rfl

theorem finrank_scalarBlock : finrank F (sttScalarBlock : Submodule F (Vec 8 F)) = 4 := by
  rw [finrank_sttCoordKernel]; rfl

theorem finrank_vectorCoBlock : finrank F (sttVectorCoBlock : Submodule F (Vec 8 F)) = 4 := by
  rw [finrank_sttCoordKernel]; rfl

/-- A four-dimensional totally singular first-input space has at least fourteen labels. -/
theorem stt_singular_four_fourteen [IsAlgClosed F] (W : Submodule F (Vec 8 F))
    (hW : finrank F W = 4) (hWs : TotallySingular W) : 14 ≤ (subspaceSupport d.a W).card := by
  have h1 := zorn_singular_four_subspace_support_lower d W hW hWs
  have h2 := zorn_no_thirteen_label_singular_four d W hW hWs
  omega

/-- Expansion of a product over the extra labels when the local second factors vanish. -/
theorem stt_sum_extras (y : Vec 8 F) (x : Vec 8 F)
    (hloc : ∀ i ∈ canonicalLocal d, dot (d.b i) y = 0) :
    zorn x y = ∑ t : canonicalExtras d, (dot (d.a t.1) x * dot (d.b t.1) y) • d.c t.1 := by
  classical
  rw [← eval_zornTensor, stt_eval_sum_smul _ d]
  rw [Finset.sum_coe_sort (canonicalExtras d) (fun t => (dot (d.a t) x * dot (d.b t) y) • d.c t)]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro t _ ht
  have hl : t ∈ canonicalLocal d := by
    by_contra h; exact ht (mem_canonicalExtras_of_not_local d h)
  rw [hloc t hl, mul_zero, zero_smul]

/-- The output factors of the seven extra labels span at most six dimensions. -/
theorem stt_extras_c_rank_le_six [IsAlgClosed F] (h11 : (canonicalLocal d).card = 11) :
    finrank F (labelSpan (F := F) d.c (canonicalExtras d)) ≤ 6 := by
  classical
  by_contra hgt
  have hO := canonicalExtras_card d h11
  have hle := stt_finrank_labelSpan_le_card d.c (canonicalExtras d)
  have hLI : LinearIndependent F (fun t : canonicalExtras d => d.c t.1) :=
    (linearIndependent_labelSpan_card d.c _).mpr (by omega)
  set Ay := activeVectorLabels d.b (Pi.single 6 1) with hAydef
  have hAyO : Ay ⊆ canonicalExtras d := stt_actB_e6_subset d h11
  -- the kernel of right multiplication by e₆ is cut out by the active labels
  have hKer : labelKernel d.a Ay = sttUOne := by
    ext x
    rw [mem_uOne_iff, stt_sum_extras d _ x (stt_local_b_e6 d h11), mem_labelKernel]
    constructor
    · intro h
      apply Finset.sum_eq_zero
      intro t _
      by_cases ht : t.1 ∈ Ay
      · rw [h t.1 ht, zero_mul, zero_smul]
      · have : dot (d.b t.1) (Pi.single 6 1) = 0 := by
          by_contra hne; exact ht ((mem_activeVectorLabels _ _ _).mpr hne)
        rw [this, mul_zero, zero_smul]
    · intro h t ht
      have hcoef := Fintype.linearIndependent_iff.mp hLI _ h ⟨t, hAyO ht⟩
      have hb : dot (d.b t) (Pi.single 6 1) ≠ 0 := (mem_activeVectorLabels _ _ _).mp ht
      exact (mul_eq_zero.mp hcoef).resolve_right hb
  have h14 := stt_singular_four_fourteen d sttUOne finrank_uOne uOne_totallySingular
  rw [← hKer] at h14
  have hsub := Finset.card_le_card (subspaceSupport_labelKernel_subset d.a Ay)
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin] at hsub
  obtain ⟨hAy4, _⟩ := stt_second_null_activity d e6_ne_zero e6_null
  have hAy : Ay.card = 4 := by
    change 4 ≤ Ay.card at hAy4
    omega
  have hrk : finrank F (labelSpan (F := F) d.a Ay) = 4 := by
    have := labelKernel_finrank d.a Ay
    rw [hKer, finrank_uOne] at this
    omega
  have hLIa : LinearIndependent F (fun t : Ay => d.a t.1) :=
    (linearIndependent_labelSpan_card d.a Ay).mpr (by rw [hAy, hrk])
  -- the last coordinate of products with e₆ vanishes, so the active outputs have no e₇-part
  have hc7 : ∀ t ∈ Ay, d.c t 7 = 0 := by
    have hsum : ∑ t : Ay, (dot (d.b t.1) (Pi.single 6 1) * d.c t.1 7) • d.a t.1 = 0 := by
      funext j
      have hz := congrFun (stt_zorn_right_e6 (Pi.single j 1 : Vec 8 F)) 7
      rw [stt_sum_extras d _ _ (stt_local_b_e6 d h11)] at hz
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, stt_dot_single_right] at hz
      have hz0 : ∑ t : canonicalExtras d, d.a t.1 j * d.b t.1 6 * d.c t.1 7 = 0 := by
        rw [hz]; simp
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, stt_dot_single_right]
      rw [Finset.sum_coe_sort Ay (fun t => d.b t 6 * d.c t 7 * d.a t j)]
      rw [Finset.sum_coe_sort (canonicalExtras d)
        (fun t => d.a t j * d.b t 6 * d.c t 7)] at hz0
      rw [← hz0, ← Finset.sum_subset hAyO]
      · exact Finset.sum_congr rfl (fun t _ => by ring)
      · intro t _ ht
        have : dot (d.b t) (Pi.single 6 1) = 0 := by
          by_contra hne; exact ht ((mem_activeVectorLabels _ _ _).mpr hne)
        rw [stt_dot_single_right] at this
        rw [this]; ring
    intro t ht
    have h := Fintype.linearIndependent_iff.mp hLIa _ hsum ⟨t, ht⟩
    exact (mul_eq_zero.mp h).resolve_left ((mem_activeVectorLabels _ _ _).mp ht)
  have hAz := stt_actC_e7_subset d h11
  obtain ⟨hAz4, _⟩ := stt_output_null_activity d e7_ne_zero e7_null
  have hdisj : Disjoint Ay (activeVectorLabels d.c (Pi.single 7 1)) := by
    rw [Finset.disjoint_left]
    intro t ht ht'
    apply (mem_activeVectorLabels _ _ _).mp ht'
    rw [stt_dot_single_right]
    exact hc7 t ht
  have hu := Finset.card_le_card (Finset.union_subset hAyO hAz)
  rw [Finset.card_union_of_disjoint hdisj] at hu
  omega

/-- Expansion of the last product coordinate over the extra labels. -/
theorem stt_seven_extras (h11 : (canonicalLocal d).card = 11) (x y : Vec 8 F) :
    zorn x y 7 = ∑ t : canonicalExtras d, dot (d.a t.1) x * dot (d.b t.1) y * d.c t.1 7 := by
  classical
  have h := congrFun (stt_eval_sum_smul _ d x y) 7
  rw [eval_zornTensor] at h
  rw [h]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_coe_sort (canonicalExtras d) (fun t => dot (d.a t) x * dot (d.b t) y * d.c t 7)]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro t _ ht
  have hl : t ∈ canonicalLocal d := by
    by_contra h; exact ht (mem_canonicalExtras_of_not_local d h)
  rw [stt_local_c7 d h11 t hl, mul_zero]

/-- The second factors of the seven extra labels span at most six dimensions. -/
theorem stt_extras_b_rank_le_six [IsAlgClosed F] (h11 : (canonicalLocal d).card = 11) :
    finrank F (labelSpan (F := F) d.b (canonicalExtras d)) ≤ 6 := by
  classical
  by_contra hgt
  have hO := canonicalExtras_card d h11
  have hle := stt_finrank_labelSpan_le_card d.b (canonicalExtras d)
  have hLI : LinearIndependent F (fun t : canonicalExtras d => d.b t.1) :=
    (linearIndependent_labelSpan_card d.b _).mpr (by omega)
  set Az := activeVectorLabels d.c (Pi.single 7 1) with hAzdef
  have hAzO : Az ⊆ canonicalExtras d := stt_actC_e7_subset d h11
  have hc7 (t : Fin 18) (ht : t ∉ Az) : d.c t 7 = 0 := by
    by_contra hne
    exact ht ((mem_activeVectorLabels _ _ _).mpr (by rw [stt_dot_single_right]; exact hne))
  have hKer : labelKernel d.a Az = sttUTwo := by
    ext x
    rw [mem_uTwo_iff, mem_labelKernel]
    constructor
    · intro h y
      rw [stt_seven_extras d h11]
      apply Finset.sum_eq_zero
      intro t _
      by_cases ht : t.1 ∈ Az
      · rw [h t.1 ht]; ring
      · rw [hc7 t.1 ht]; ring
    · intro h t ht
      have hvec : ∑ s : canonicalExtras d, (dot (d.a s.1) x * d.c s.1 7) • d.b s.1 = 0 := by
        funext j
        have hj := h (Pi.single j 1)
        rw [stt_seven_extras d h11] at hj
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        rw [← hj]
        exact Finset.sum_congr rfl (fun s _ => by rw [stt_dot_single_right]; ring)
      have hcoef := Fintype.linearIndependent_iff.mp hLI _ hvec ⟨t, hAzO ht⟩
      have hct : d.c t 7 ≠ 0 := by
        have := (mem_activeVectorLabels _ _ _).mp ht
        rwa [stt_dot_single_right] at this
      exact (mul_eq_zero.mp hcoef).resolve_right hct
  have h14 := stt_singular_four_fourteen d sttUTwo finrank_uTwo uTwo_totallySingular
  rw [← hKer] at h14
  have hsub := Finset.card_le_card (subspaceSupport_labelKernel_subset d.a Az)
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin] at hsub
  obtain ⟨hAz4, _⟩ := stt_output_null_activity d e7_ne_zero e7_null
  have hAz : Az.card = 4 := by
    change 4 ≤ Az.card at hAz4
    omega
  have hrk : finrank F (labelSpan (F := F) d.a Az) = 4 := by
    have := labelKernel_finrank d.a Az
    rw [hKer, finrank_uTwo] at this
    omega
  have hLIa : LinearIndependent F (fun t : Az => d.a t.1) :=
    (linearIndependent_labelSpan_card d.a Az).mpr (by rw [hAz, hrk])
  have hb6 : ∀ t ∈ Az, dot (d.b t) (Pi.single 6 1) = 0 := by
    have hsum : ∑ t : Az, (dot (d.b t.1) (Pi.single 6 1) * d.c t.1 7) • d.a t.1 = 0 := by
      funext j
      have hz : zorn (Pi.single j 1 : Vec 8 F) (Pi.single 6 1) 7 = 0 := by
        rw [stt_zorn_right_e6]; simp
      rw [stt_seven_extras d h11] at hz
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [Finset.sum_coe_sort Az (fun t => dot (d.b t) (Pi.single 6 1) * d.c t 7 * d.a t j)]
      rw [Finset.sum_coe_sort (canonicalExtras d)
        (fun t => dot (d.a t) (Pi.single j 1) * dot (d.b t) (Pi.single 6 1) * d.c t 7)] at hz
      rw [← hz, ← Finset.sum_subset hAzO]
      · exact Finset.sum_congr rfl (fun t _ => by simp only [stt_dot_single_right]; ring)
      · intro t _ ht
        rw [hc7 t ht]; ring
    intro t ht
    have h := Fintype.linearIndependent_iff.mp hLIa _ hsum ⟨t, ht⟩
    have hct : d.c t 7 ≠ 0 := by
      have := (mem_activeVectorLabels _ _ _).mp ht
      rwa [stt_dot_single_right] at this
    exact (mul_eq_zero.mp h).resolve_right hct
  have hAy := stt_actB_e6_subset d h11
  obtain ⟨hAy4, _⟩ := stt_second_null_activity d e6_ne_zero e6_null
  have hdisj : Disjoint Az (activeVectorLabels d.b (Pi.single 6 1)) := by
    rw [Finset.disjoint_left]
    intro t ht ht'
    exact (mem_activeVectorLabels _ _ _).mp ht' (hb6 t ht)
  have hu := Finset.card_le_card (Finset.union_subset hAzO hAy)
  rw [Finset.card_union_of_disjoint hdisj] at hu
  omega

end Canonical

end OctonionRank
