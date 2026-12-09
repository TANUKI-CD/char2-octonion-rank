import OctonionRank.LowerBound.SingularSixCircuitMixedGroups
import OctonionRank.LowerBound.SingularThreeTwelveBound

/-! The mixed ranks `(7,8)` are impossible for a totally singular six-circuit annihilator in
canonical position. The graded pole bound for ranks `7` and `8` is applied to the local labels;
the defects of the groups of proportional local forms are the kernel dimensions surviving the
other local labels, and the missing second line `y₀ = e₆` is supported on four or on all six
circuit labels. Both cases contradict the pole-line charge count of
`SingularSixCircuitMixedEndgame`. -/

namespace OctonionRank

open Module
open scoped Classical

variable {F : Type*} [Field F]

/-- Canonical mixed-rank exclusion. -/
theorem zorn_canonical_mixed_six_circuit_false [CharP F 2] [IsAlgClosed F] (h5 : ZornNoFiveCircuit F)
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (S : Finset (Fin 18))
    (hS : ZornSixLabelCircuit d.a S) (hW : labelKernel d.a S = canonicalSingularThreeSpace)
    (hb : finrank F (labelSpan (F := F) d.b (Finset.univ \ S)) = 7)
    (hc : finrank F (labelSpan (F := F) d.c (Finset.univ \ S)) = 8) : False := by
  have h12 : ZornSingularThreeUsesTwelve F := zorn_singular_three_uses_twelve
  have hWN : TotallySingular (labelKernel d.a S) := hW ▸ canonicalSingularThreeSpace_totallySingular
  have hL : canonicalLocal d = Finset.univ \ S := by
    have h := zorn_singular_six_circuit_support h12 d S hS hWN
    rw [hW] at h
    exact h
  have hLcard : (canonicalLocal d).card = 12 := by
    rw [hL, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      hS.1]
  obtain ⟨hFA, -, hFC⟩ := zorn_five_wise_all_modes h5 d
  obtain ⟨y0, hy0K, hy0, hy0Q, hy0S, hy0card⟩ :=
    zorn_singular_six_circuit_second_missing_input d S hS hFA hFC hb
  have hy0L : ∀ t ∉ S, dot (d.b t) y0 = 0 := fun t ht =>
    (mem_labelKernel _ _ _).mp hy0K t (by simp [ht])
  have hy0c : ∀ i : Fin 8, i ≠ 6 → y0 i = 0 := by
    apply zorn_canonical_right_annihilator
    intro w hw
    rw [← hW] at hw
    exact zorn_eq_zero_of_complementary_kernels d S (Finset.univ \ S)
      (fun t => by by_cases h : t ∈ S <;> simp [h]) hw hy0K
  have hb1 : finrank F (labelKernel d.b (canonicalLocal d)) = 1 := by
    have := labelKernel_finrank d.b (canonicalLocal d)
    rw [hL] at this ⊢
    omega
  have hc0 : finrank F (labelKernel d.c (canonicalLocal d)) = 0 := by
    have := labelKernel_finrank d.c (canonicalLocal d)
    rw [hL] at this ⊢
    omega
  -- the graded pole bound on the local labels
  have hα := localForm_ne_zero d
  have hb7 : finrank F (LinearMap.range (localSecond d)) = 7 := by
    rw [finrank_range_localSecond, hL, hb]
  have hc8 : finrank F (LinearMap.range (localOutput d)) = 8 := by
    rw [finrank_range_localOutput, hL, hc]
  have hcard : Fintype.card (canonicalLocal d) = 12 := by simp [hLcard]
  obtain ⟨hloss, hsB, hsC, hX⟩ := zorn_graded_pole_bound_eight_detailed (localForm d) hα
    (localSecond d) (localOutput d) (local_factorization d) hb7 hc8 (by rw [hb7, hc8, hcard])
  rw [hb7] at hsB hX
  rw [hc8] at hsC hX
  obtain ⟨X, hX0, hXsep, hU, hM⟩ :=
    stt_form_arrangement (localForm d) hα (formGroups (localForm d)) (subset_refl _)
  obtain ⟨sB, sC, hcount, hBsum, hCsum⟩ := hX X hX0 hXsep
  let A : MixedLines (Finset (canonicalLocal d)) (Vec 3 F) :=
    { G := formGroups (localForm d)
      n := Finset.card
      lB := galeLossB (localSecond d)
      lC := galeLossC (localOutput d)
      X := X
      V := sttVanishingGroups (localForm d) (formGroups (localForm d))
      sB := sB
      sC := sC
      V_sub := fun x _ => Finset.filter_subset _ _
      sum_n := by rw [sum_card_formGroups hα, hcard]
      n_pos := fun J hJ => by
        obtain ⟨j, rfl⟩ := exists_rep_of_mem_formGroups hJ
        exact Finset.card_pos.mpr ⟨j, self_mem_formGroup _ j⟩
      loss := hloss
      sumB := by omega
      sumC := by omega
      unique := fun x hx y hy hxy => by convert hU x hx y hy hxy
      meet := hM
      count := fun x hx => by
        have h := hcount x hx
        unfold poleCountAt at h
        convert h using 2
        unfold sttVanishingGroups
        rw [Finset.filter_filter]
        apply Finset.filter_congr
        intro J _
        unfold IsPoleGroup
        exact and_comm
      orderB := hBsum
      orderC := hCsum }
  -- group facts
  have hpen : ∀ J ∈ A.G, IsPencilGroup d (localLabels d J) := fun J hJ =>
    localLabels_isPencilGroup d hJ
  have hkb : ∀ J ∈ A.G, A.lB J + 1 = finrank F (labelKernel d.b (canonicalLocal d \ localLabels d J)) :=
    fun J _ => by have := galeLossB_localSecond d J; change galeLossB _ J + 1 = _; omega
  have hkc : ∀ J ∈ A.G, A.lC J = finrank F (labelKernel d.c (canonicalLocal d \ localLabels d J)) :=
    fun J _ => by have := galeLossC_localOutput d J; change galeLossC _ J = _; omega
  have hpk : ∀ J ∈ A.G, A.lB J ≤ 1 ∧ A.lC J ≤ 2 := by
    intro J hJ
    obtain ⟨-, x₁, x₂, hx, h₁, h₂⟩ := hpen J hJ
    obtain ⟨h1, -, h2, -⟩ := zorn_local_pencil_kernels d (localLabels d J) hx h₁ h₂
    have := hkb J hJ
    have := hkc J hJ
    omega
  have hn : ∀ J ∈ A.G, A.n J = (localLabels d J).card := fun J _ => (localLabels_card d J).symm
  have hn4 : ∀ J ∈ A.G, (localLabels d J).card ≤ 4 := by
    intro J hJ
    have := A.loss J hJ
    have := hpk J hJ
    have := hn J hJ
    omega
  have hB1 : ∀ J ∈ A.G, A.lB J ≤ 1 := fun J hJ => (hpk J hJ).1
  have hsingleB : ∀ J ∈ A.G, A.n J = 1 → A.lB J = 0 := by
    intro J hJ h1
    by_contra h0
    have h2 := zorn_local_second_loss_card d (canonicalLocal d) (localLabels d J)
      (localLabels_subset d J) hLcard (by have := hkb J hJ; omega)
    have := hn J hJ
    omega
  have hdisj : ∀ J ∈ A.G, ∀ K ∈ A.G, J ≠ K → Disjoint (localLabels d J) (localLabels d K) :=
    fun J hJ K hK hJK => localLabels_disjoint d hJ hK hJK
  have hGpair : ∀ J ∈ A.G, ∀ K ∈ A.G, J ≠ K → A.lB J = 1 → A.lB K = 1 → 6 ≤ A.n J + A.n K := by
    intro J hJ K hK hJK hJ1 hK1
    have := mixed_gloss_pair h12 d S hS hL y0 hy0 hy0L hy0c (localLabels d J) (localLabels d K)
      (hpen J hJ) (hpen K hK) (hdisj J hJ K hK hJK) hb1
      (by have := hkb J hJ; omega) (by have := hkb K hK; omega)
    rw [hn J hJ, hn K hK]
    exact this
  have hG3 : (A.G.filter (fun J => A.lB J = 1)).card ≤ 3 := by
    by_contra h4
    push Not at h4
    obtain ⟨s, hs, hs4⟩ := Finset.exists_subset_card_eq (show 4 ≤ (A.G.filter (fun J => A.lB J = 1)).card by omega)
    let e := s.equivFin
    have hsG : ∀ k : Fin 4, (e.symm (Fin.cast hs4.symm k)).1 ∈ A.G ∧
        A.lB (e.symm (Fin.cast hs4.symm k)).1 = 1 := fun k =>
      Finset.mem_filter.mp (hs (e.symm (Fin.cast hs4.symm k)).2)
    apply mixed_gloss_at_most_three d S hL y0 hy0 hy0L hy0c
      (fun k => localLabels d (e.symm (Fin.cast hs4.symm k)).1)
      (fun k => hpen _ (hsG k).1)
      (fun i j hij => hdisj _ (hsG i).1 _ (hsG j).1 (fun h => hij (by
        have := e.symm.injective (Subtype.ext h)
        exact Fin.cast_injective _ this)))
      hb1
      (fun k => by have := hkb _ (hsG k).1; have := (hsG k).2; omega)
  have hmult : ∀ x ∈ A.X, A.mult x + (activeLabels d
      ((canonicalSingularThree : Matrix (Fin 8) (Fin 3) F).mulVec x)).card = 12 := by
    intro x _
    rw [← hLcard]
    exact local_mult_add_activity d x
  rcases hy0card with h4 | h6
  · -- four-term missing second line
    apply A.mixed_four_lines_false hB1 hsingleB
    · intro J hJ hJ2
      by_contra h0
      exact mixed_four_no_floss h5 d S hS hL y0 hy0 hy0Q hy0L hy0c h4 (localLabels d J) (hpen J hJ)
        (by have := hn J hJ; omega) (by have := hkc J hJ; omega)
    · intro x hx
      have := mixed_four_point_activity h5 d S hL y0 hy0 hy0Q hy0L h12 h4 x (hX0 x hx)
      have := hmult x hx
      omega
  · -- six-term missing second line
    have hy0S6 : activeVectorLabels d.b y0 = S :=
      Finset.eq_of_subset_of_card_le hy0S (by rw [h6, hS.1])
    have hout : ∀ J ∈ A.G, A.lC J ≤ 1 ∧ (A.n J = 1 → A.lC J = 0) := by
      intro J hJ
      obtain ⟨-, x₁, x₂, hx, h₁, h₂⟩ := hpen J hJ
      obtain ⟨h1, h2⟩ := mixed_six_output_loss h12 h5 d S hS hL y0 hy0 hy0Q hy0L hy0c hy0S6 hc0
        (localLabels d J) (localLabels_subset d J) hx h₁ h₂ (hn4 J hJ)
      have := hkc J hJ
      have := hn J hJ
      refine ⟨by omega, fun hJ1 => ?_⟩
      have := h2 (by omega)
      omega
    apply A.mixed_six_lines_false hB1 (fun J hJ => (hout J hJ).1)
      (fun J hJ h1 => ⟨hsingleB J hJ h1, (hout J hJ).2 h1⟩) hGpair
    · intro J hJ K hK hJK hJ1 hK1
      have := mixed_six_floss_pair h12 h5 d S hS hL y0 hy0 hy0Q hy0L hy0c hy0S6 hc0
        (localLabels d J) (localLabels d K) (hpen J hJ) (hpen K hK) (hdisj J hJ K hK hJK)
        (by have := hkc J hJ; omega) (by have := hkc K hK; omega)
      rw [hn J hJ, hn K hK]
      exact this
    · exact hG3
    · intro x hx
      have ha := mixed_point_activity h12 h5 d x (hX0 x hx)
      have h4 := mixed_six_point_not_four h5 d S hS hL y0 hy0 hy0Q hy0L hy0S6 x (hX0 x hx)
      have := hmult x hx
      simp only at ha
      omega

/-- The mixed ranks `(7,8)` do not occur for a totally singular six-circuit annihilator. -/
theorem zorn_no_mixed_singular_six_circuit [CharP F 2] [IsAlgClosed F] (h5 : ZornNoFiveCircuit F) :
    ZornNoMixedSingularSixCircuit F := by
  intro d S hS hWN ⟨hb, hc⟩
  obtain ⟨d', hK, hR⟩ := zorn_transport_singular_three_to_canonical d S
    (zorn_six_circuit_labelKernel_finrank d.a S hS) hWN
  have hS' : ZornSixLabelCircuit d'.a S :=
    ⟨hS.1, (hR S).1.trans hS.2.1, fun i hi => (hR _).1.trans (hS.2.2 i hi)⟩
  exact zorn_canonical_mixed_six_circuit_false h5 d' S hS' hK
    ((hR _).2.1.trans hb) ((hR _).2.2.trans hc)

end OctonionRank
