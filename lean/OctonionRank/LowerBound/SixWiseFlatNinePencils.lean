import OctonionRank.LowerBound.SixWiseFlatShortPairs

/-! Sparse totally singular pencils. Under six-wise independence and the absence of ten-label
six-dimensional spans, a totally singular two-space supported on at most ten labels uses
exactly nine, and both opposing coefficient spans on those nine labels have rank six. -/

namespace OctonionRank

namespace SixWiseFlat

open Module

variable {F : Type*} [Field F]

/-- Two nonzero inputs of a two-space are proportional, or no label of its support vanishes at
both. -/
theorem pencil_proportional_or_cover {r : ℕ} (v : Fin r → Vec 8 F)
    {W : Submodule F (Vec 8 F)} (hW : finrank F W = 2) {y y' : Vec 8 F}
    (hy : y ∈ W) (hy' : y' ∈ W) (hy0 : y ≠ 0) :
    (∃ s : F, y' = s • y) ∨
      ∀ t ∈ subspaceSupport v W, t ∈ activeVectorLabels v y ∨ t ∈ activeVectorLabels v y' := by
  by_contra! h
  obtain ⟨hprop, t, ht, hty, hty'⟩ := h
  rw [mem_activeVectorLabels, not_not] at hty hty'
  obtain ⟨x, hx, hxt⟩ := (mem_subspaceSupport v W t).mp ht
  let K : Submodule F (Vec 8 F) := W ⊓ LinearMap.ker (dotLinear (v t))
  have hK : 2 ≤ finrank F K :=
    two_le_finrank_of_pair (W := K) ⟨hy, hty⟩ ⟨hy', hty'⟩ hy0 hprop
  have hKW : K = W := Submodule.eq_of_le_of_finrank_le inf_le_left (by omega)
  have hxK : x ∈ K := hKW ▸ hx
  exact hxt hxK.2

theorem activeVectorLabels_subset_support {r : ℕ} (v : Fin r → Vec 8 F)
    {W : Submodule F (Vec 8 F)} {y : Vec 8 F} (hy : y ∈ W) :
    activeVectorLabels v y ⊆ subspaceSupport v W := fun t ht =>
  (mem_subspaceSupport v W t).mpr ⟨y, hy, (mem_activeVectorLabels v y t).mp ht⟩

theorem dot_smul_right' (a x : Vec 8 F) (c : F) : dot a (c • x) = c * dot a x := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

variable (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)

/-- Two rank-six active sets covering a ten-label support contradict the absence of ten-label
flats. -/
theorem zorn_cover_rank_six_contra (v : Fin 18 → Vec 8 F)
    (hv : ∀ I : Finset (Fin 18), I.card = 6 → finrank F (labelSpan (F := F) v I) = 6)
    (hN : ∀ T : Finset (Fin 18), T.card = 10 → 7 ≤ finrank F (labelSpan (F := F) v T))
    {S1 S2 : Finset (Fin 18)} (h1 : 8 ≤ S1.card) (h2 : 8 ≤ S2.card)
    (hU : (S1 ∪ S2).card = 10)
    (hr1 : finrank F (labelSpan (F := F) v S1) = 6)
    (hr2 : finrank F (labelSpan (F := F) v S2) = 6) : False := by
  classical
  have hi := Finset.card_union_add_card_inter S1 S2
  have h6 := finrank_labelSpan_union_eq_six v hv hr1 hr2 (by omega)
  have h7 := seven_le_finrank_of_noTenFlat v hN (S := S1 ∪ S2) (by omega)
  omega

/-- A nonzero null first input with eight active labels has opposing ranks six and six. -/
theorem zorn_eight_active_ranks (hS : ZornSixWise d) {x : Vec 8 F} (hx : x ≠ 0)
    (hq : zornNorm x = 0) (h8 : (activeLabels d x).card = 8) :
    finrank F (labelSpan (F := F) d.b (activeLabels d x)) = 6 ∧
      finrank F (labelSpan (F := F) d.c (activeLabels d x)) = 6 := by
  have hsum := zorn_null_opposing_rank_sum d hx hq
  have hb := six_le_finrank_labelSpan d.b (fun I hI => (hS I hI).2.1)
    (S := activeLabels d x) (by omega)
  have hc := six_le_finrank_labelSpan d.c (fun I hI => (hS I hI).2.2)
    (S := activeLabels d x) (by omega)
  omega

/-- A nonzero null first input with nine active labels has an opposing rank six. -/
theorem zorn_nine_active_ranks (hS : ZornSixWise d) {x : Vec 8 F} (hx : x ≠ 0)
    (hq : zornNorm x = 0) (h9 : (activeLabels d x).card = 9) :
    finrank F (labelSpan (F := F) d.b (activeLabels d x)) = 6 ∨
      finrank F (labelSpan (F := F) d.c (activeLabels d x)) = 6 := by
  have hsum := zorn_null_opposing_rank_sum d hx hq
  have hb := six_le_finrank_labelSpan d.b (fun I hI => (hS I hI).2.1)
    (S := activeLabels d x) (by omega)
  have hc := six_le_finrank_labelSpan d.c (fun I hI => (hS I hI).2.2)
    (S := activeLabels d x) (by omega)
  omega

theorem zornCycle_cycle_dot_b (i : Fin 18) (x : Vec 8 F) :
    dot ((zornCycle (zornCycle d)).b i) (zornOutputCycleInputEquiv x) = dot (d.c i) x := by
  rw [show (zornCycle (zornCycle d)).b i = (zornCycle d).a i from zornCycle_b _ i, zornCycle_dot_a]

theorem zornCycle_cycle_dot_c (i : Fin 18) (x : Vec 8 F) :
    dot ((zornCycle (zornCycle d)).c i) (zornOutputCycleInputEquiv x) = dot (d.a i) x := by
  rw [zornCycle_dot_c, zornCycle_b]

variable [IsAlgClosed F]

/-- Sparse totally singular first pencils: support exactly nine with opposing ranks six. -/
theorem zorn_singular_pencil_support_nine (hS : ZornSixWise d) (hN : ZornNoTenFlat d)
    (W : Submodule F (Vec 8 F)) (hW : finrank F W = 2) (hSing : TotallySingular W)
    (hU : (subspaceSupport d.a W).card ≤ 10) :
    (subspaceSupport d.a W).card = 9 ∧
      finrank F (labelSpan (F := F) d.b (subspaceSupport d.a W)) = 6 ∧
      finrank F (labelSpan (F := F) d.c (subspaceSupport d.a W)) = 6 := by
  classical
  set U := subspaceSupport d.a W with hUdef
  have h8 : 8 ≤ U.card := zorn_two_subspace_support_lower d W (by omega)
  choose r hrW hr0 hrt using fun t => pencil_exists_nonzero_root W hW (d.a t)
  have hact (t : Fin 18) : activeLabels d (r t) ⊆ U.erase t := by
    intro s hs
    refine Finset.mem_erase.mpr ⟨?_, activeVectorLabels_subset_support d.a (hrW t) hs⟩
    intro hst
    rw [hst] at hs
    exact (mem_activeLabels d (r t) t).mp hs (hrt t)
  have hcardle (t : Fin 18) (ht : t ∈ U) : (activeLabels d (r t)).card ≤ U.card - 1 := by
    have h := Finset.card_le_card (hact t)
    rwa [Finset.card_erase_of_mem ht] at h
  have hnull (y : Vec 8 F) (hy : y ∈ W) : zornNorm y = 0 := hSing y hy
  -- Roots with at most seven active labels have four.
  have hshort (t : Fin 18) (h7 : (activeLabels d (r t)).card ≤ 7) :
      (activeLabels d (r t)).card = 4 :=
    zorn_sixWise_null_first_card d hS (hr0 t) (hnull _ (hrW t)) h7
  -- Three labels whose roots are not short.
  obtain ⟨Q, hQU, hQ3, hQ8⟩ : ∃ Q ⊆ U, 3 ≤ Q.card ∧ ∀ t ∈ Q, 8 ≤ (activeLabels d (r t)).card := by
    by_cases hex : ∃ t0 ∈ U, (activeLabels d (r t0)).card ≤ 7
    · obtain ⟨t0, -, h7⟩ := hex
      have h4 := hshort t0 h7
      refine ⟨activeLabels d (r t0), (hact t0).trans (Finset.erase_subset _ _), by omega,
        fun t ht => ?_⟩
      by_contra! hlt
      have h4' := hshort t (by omega)
      obtain ⟨s, hs⟩ := zorn_first_four_active_unique d hN (hr0 t0) h4 h4'
      have hz := hrt t
      rw [hs, dot_smul_right'] at hz
      rcases mul_eq_zero.mp hz with h | h
      · exact hr0 t (by rw [hs, h, zero_smul])
      · exact (mem_activeLabels d (r t0) t).mp ht h
    · push Not at hex
      exact ⟨U, subset_rfl, by omega, fun t ht => by have := hex t ht; omega⟩
  obtain ⟨t1, t2, t3, ht1, ht2, ht3, h12, h13, h23⟩ := Finset.two_lt_card_iff.mp (by omega : 2 < Q.card)
  have hU9 : 9 ≤ U.card := by
    have := hQ8 t1 ht1
    have := hcardle t1 (hQU ht1)
    omega
  have hb := fun I hI => (hS I hI).2.1
  have hc := fun I hI => (hS I hI).2.2
  by_cases h10 : U.card = 10
  · exfalso
    -- each non-short root has eight or nine active labels and a rank-six opposing mode
    have hcover (t t' : Fin 18) (hne : ∀ s : F, r t' ≠ s • r t) :
        (activeLabels d (r t) ∪ activeLabels d (r t')).card = 10 := by
      have hsub : activeLabels d (r t) ∪ activeLabels d (r t') = U := by
        apply Finset.Subset.antisymm
        · exact Finset.union_subset ((hact t).trans (Finset.erase_subset _ _))
            ((hact t').trans (Finset.erase_subset _ _))
        · intro s hs
          rcases pencil_proportional_or_cover d.a hW (hrW t) (hrW t') (hr0 t) with h | h
          · obtain ⟨c, hc⟩ := h
            exact absurd hc (hne c)
          · rcases h s hs with h' | h'
            · exact Finset.mem_union_left _ h'
            · exact Finset.mem_union_right _ h'
      rw [hsub, h10]
    have hpair (t t' : Fin 18) (ht : t ∈ Q) (ht' : t' ∈ Q) (hne : ∀ s : F, r t' ≠ s • r t)
        (hmode : (finrank F (labelSpan (F := F) d.b (activeLabels d (r t))) = 6 ∧
            finrank F (labelSpan (F := F) d.b (activeLabels d (r t'))) = 6) ∨
          (finrank F (labelSpan (F := F) d.c (activeLabels d (r t))) = 6 ∧
            finrank F (labelSpan (F := F) d.c (activeLabels d (r t'))) = 6)) : False := by
      rcases hmode with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact zorn_cover_rank_six_contra d.b hb (fun T hT => (hN T hT).2.1) (hQ8 t ht)
          (hQ8 t' ht') (hcover t t' hne) h1 h2
      · exact zorn_cover_rank_six_contra d.c hc (fun T hT => (hN T hT).2.2) (hQ8 t ht)
          (hQ8 t' ht') (hcover t t' hne) h1 h2
    have hmodes (t : Fin 18) (ht : t ∈ Q) :
        finrank F (labelSpan (F := F) d.b (activeLabels d (r t))) = 6 ∨
          finrank F (labelSpan (F := F) d.c (activeLabels d (r t))) = 6 := by
      have h8' := hQ8 t ht
      have h9' := hcardle t (hQU ht)
      rcases (show (activeLabels d (r t)).card = 8 ∨ (activeLabels d (r t)).card = 9 by omega)
        with h | h
      · exact Or.inl (zorn_eight_active_ranks d hS (hr0 t) (hnull _ (hrW t)) h).1
      · exact zorn_nine_active_ranks d hS (hr0 t) (hnull _ (hrW t)) h
    -- a proportional pair of roots kills two labels at once
    have hprop_eight (t t' : Fin 18) (ht : t ∈ Q) (ht' : t' ∈ Q) (htt' : t ≠ t') (s : F)
        (hs : r t' = s • r t) : (activeLabels d (r t)).card = 8 := by
      have hs0 : s ≠ 0 := fun h => hr0 t' (by rw [hs, h, zero_smul])
      have ht'r : t' ∉ activeLabels d (r t) := by
        intro hm
        have hz := hrt t'
        rw [hs, dot_smul_right'] at hz
        exact (mem_activeLabels d (r t) t').mp hm ((mul_eq_zero.mp hz).resolve_left hs0)
      have hsub : activeLabels d (r t) ⊆ (U.erase t).erase t' := fun s' hs' =>
        Finset.mem_erase.mpr ⟨fun h => ht'r (h ▸ hs'), hact t hs'⟩
      have hc' := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨htt'.symm, hQU ht'⟩),
        Finset.card_erase_of_mem (hQU ht), h10] at hc'
      have := hQ8 t ht
      omega
    have hboth (t : Fin 18) (ht : t ∈ Q) (h8' : (activeLabels d (r t)).card = 8) :=
      zorn_eight_active_ranks d hS (hr0 t) (hnull _ (hrW t)) h8'
    by_cases p12 : ∃ s : F, r t2 = s • r t1
    · obtain ⟨s, hs⟩ := p12
      have e1 := hprop_eight t1 t2 ht1 ht2 h12 s hs
      obtain ⟨hb1, hc1⟩ := hboth t1 ht1 e1
      by_cases p13 : ∃ s : F, r t3 = s • r t1
      · obtain ⟨s', hs'⟩ := p13
        -- three labels vanish at the same root
        have hs0 : s ≠ 0 := fun h => hr0 t2 (by rw [hs, h, zero_smul])
        have hs0' : s' ≠ 0 := fun h => hr0 t3 (by rw [hs', h, zero_smul])
        have hn2 : t2 ∉ activeLabels d (r t1) := by
          intro hm
          have hz := hrt t2
          rw [hs, dot_smul_right'] at hz
          exact (mem_activeLabels d (r t1) t2).mp hm ((mul_eq_zero.mp hz).resolve_left hs0)
        have hn3 : t3 ∉ activeLabels d (r t1) := by
          intro hm
          have hz := hrt t3
          rw [hs', dot_smul_right'] at hz
          exact (mem_activeLabels d (r t1) t3).mp hm ((mul_eq_zero.mp hz).resolve_left hs0')
        have hsub : activeLabels d (r t1) ⊆ ((U.erase t1).erase t2).erase t3 := fun s'' hs'' =>
          Finset.mem_erase.mpr ⟨fun h => hn3 (h ▸ hs''), Finset.mem_erase.mpr
            ⟨fun h => hn2 (h ▸ hs''), hact t1 hs''⟩⟩
        have hc' := Finset.card_le_card hsub
        have hm3 : t3 ∈ (U.erase t1).erase t2 :=
          Finset.mem_erase.mpr ⟨h23.symm, Finset.mem_erase.mpr ⟨h13.symm, hQU ht3⟩⟩
        have hm2 : t2 ∈ U.erase t1 := Finset.mem_erase.mpr ⟨h12.symm, hQU ht2⟩
        rw [Finset.card_erase_of_mem hm3, Finset.card_erase_of_mem hm2,
          Finset.card_erase_of_mem (hQU ht1), h10] at hc'
        omega
      · push Not at p13
        rcases hmodes t3 ht3 with h | h
        · exact hpair t1 t3 ht1 ht3 p13 (Or.inl ⟨hb1, h⟩)
        · exact hpair t1 t3 ht1 ht3 p13 (Or.inr ⟨hc1, h⟩)
    · push Not at p12
      by_cases p13 : ∃ s : F, r t3 = s • r t1
      · obtain ⟨s, hs⟩ := p13
        obtain ⟨hb1, hc1⟩ := hboth t1 ht1 (hprop_eight t1 t3 ht1 ht3 h13 s hs)
        rcases hmodes t2 ht2 with h | h
        · exact hpair t1 t2 ht1 ht2 p12 (Or.inl ⟨hb1, h⟩)
        · exact hpair t1 t2 ht1 ht2 p12 (Or.inr ⟨hc1, h⟩)
      · push Not at p13
        by_cases p23 : ∃ s : F, r t3 = s • r t2
        · obtain ⟨s, hs⟩ := p23
          obtain ⟨hb2, hc2⟩ := hboth t2 ht2 (hprop_eight t2 t3 ht2 ht3 h23 s hs)
          rcases hmodes t1 ht1 with h | h
          · exact hpair t1 t2 ht1 ht2 p12 (Or.inl ⟨h, hb2⟩)
          · exact hpair t1 t2 ht1 ht2 p12 (Or.inr ⟨h, hc2⟩)
        · push Not at p23
          rcases hmodes t1 ht1 with h1 | h1 <;> rcases hmodes t2 ht2 with h2 | h2 <;>
            rcases hmodes t3 ht3 with h3 | h3
          · exact hpair t1 t2 ht1 ht2 p12 (Or.inl ⟨h1, h2⟩)
          · exact hpair t1 t2 ht1 ht2 p12 (Or.inl ⟨h1, h2⟩)
          · exact hpair t1 t3 ht1 ht3 p13 (Or.inl ⟨h1, h3⟩)
          · exact hpair t2 t3 ht2 ht3 p23 (Or.inr ⟨h2, h3⟩)
          · exact hpair t2 t3 ht2 ht3 p23 (Or.inl ⟨h2, h3⟩)
          · exact hpair t1 t3 ht1 ht3 p13 (Or.inr ⟨h1, h3⟩)
          · exact hpair t1 t2 ht1 ht2 p12 (Or.inr ⟨h1, h2⟩)
          · exact hpair t1 t2 ht1 ht2 p12 (Or.inr ⟨h1, h2⟩)
  · have hU9' : U.card = 9 := by omega
    have hfull (t : Fin 18) (ht : t ∈ Q) : activeLabels d (r t) = U.erase t := by
      apply Finset.eq_of_subset_of_card_le (hact t)
      rw [Finset.card_erase_of_mem (hQU ht)]
      have := hQ8 t ht
      omega
    have h8a (t : Fin 18) (ht : t ∈ Q) : (activeLabels d (r t)).card = 8 := by
      rw [hfull t ht, Finset.card_erase_of_mem (hQU ht), hU9']
    obtain ⟨hb1, hc1⟩ := zorn_eight_active_ranks d hS (hr0 t1) (hnull _ (hrW t1)) (h8a t1 ht1)
    obtain ⟨hb2, hc2⟩ := zorn_eight_active_ranks d hS (hr0 t2) (hnull _ (hrW t2)) (h8a t2 ht2)
    rw [hfull t1 ht1] at hb1 hc1
    rw [hfull t2 ht2] at hb2 hc2
    have hunion : U.erase t1 ∪ U.erase t2 = U := by
      ext s
      simp only [Finset.mem_union, Finset.mem_erase]
      constructor
      · rintro (⟨-, h⟩ | ⟨-, h⟩) <;> exact h
      · intro h
        by_cases hs : s = t1
        · exact Or.inr ⟨fun h' => h12 (hs.symm.trans h'), h⟩
        · exact Or.inl ⟨hs, h⟩
    have hinter : 6 ≤ (U.erase t1 ∩ U.erase t2).card := by
      have hi := Finset.card_union_add_card_inter (U.erase t1) (U.erase t2)
      rw [hunion, Finset.card_erase_of_mem (hQU ht1), Finset.card_erase_of_mem (hQU ht2),
        hU9'] at hi
      omega
    refine ⟨hU9', ?_, ?_⟩
    · rw [← hunion]
      exact finrank_labelSpan_union_eq_six d.b hb hb1 hb2 hinter
    · rw [← hunion]
      exact finrank_labelSpan_union_eq_six d.c hc hc1 hc2 hinter

/-- Sparse totally singular second pencils. -/
theorem zorn_second_singular_pencil_support_nine (hS : ZornSixWise d) (hN : ZornNoTenFlat d)
    (W : Submodule F (Vec 8 F)) (hW : finrank F W = 2) (hSing : TotallySingular W)
    (hU : (subspaceSupport d.b W).card ≤ 10) :
    (subspaceSupport d.b W).card = 9 ∧
      finrank F (labelSpan (F := F) d.c (subspaceSupport d.b W)) = 6 ∧
      finrank F (labelSpan (F := F) d.a (subspaceSupport d.b W)) = 6 := by
  let G := zornCycle (zornCycle d)
  have hGa : G.a = d.b := funext (zornCycle_cycle_a d)
  have h := zorn_singular_pencil_support_nine G hS.cycle.cycle hN.cycle.cycle W hW hSing
    (by rw [hGa]; exact hU)
  rw [hGa, finrank_labelSpan_of_dot d.c G.b zornOutputCycleInputEquiv (zornCycle_cycle_dot_b d),
    finrank_labelSpan_of_dot d.a G.c zornOutputCycleInputEquiv (zornCycle_cycle_dot_c d)] at h
  exact h

/-- Sparse totally singular third pencils. -/
theorem zorn_third_singular_pencil_support_nine (hS : ZornSixWise d) (hN : ZornNoTenFlat d)
    (W : Submodule F (Vec 8 F)) (hW : finrank F W = 2) (hSing : TotallySingular W)
    (hU : (subspaceSupport d.c W).card ≤ 10) :
    (subspaceSupport d.c W).card = 9 ∧
      finrank F (labelSpan (F := F) d.a (subspaceSupport d.c W)) = 6 ∧
      finrank F (labelSpan (F := F) d.b (subspaceSupport d.c W)) = 6 := by
  let D := zornCycle d
  have hSupp := subspaceSupport_map_of_dot d.c D.a zornOutputCycleInputEquiv (zornCycle_dot_a d) W
  have h := zorn_singular_pencil_support_nine D hS.cycle hN.cycle
    (W.map zornOutputCycleInputEquiv.toLinearMap)
    (by rw [LinearEquiv.finrank_map_eq]; exact hW) ((totallySingular_map_cycle W).mpr hSing)
    (by rw [hSupp]; exact hU)
  rw [hSupp, show D.b = d.a from funext (zornCycle_b d),
    finrank_labelSpan_of_dot d.b D.c zornOutputCycleInputEquiv (zornCycle_dot_c d)] at h
  exact h

end SixWiseFlat

end OctonionRank
