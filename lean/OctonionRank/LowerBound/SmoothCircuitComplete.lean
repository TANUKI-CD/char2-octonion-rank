import OctonionRank.LowerBound.SmoothCircuitReduction
import OctonionRank.LowerBound.ThreeShortSpin
import OctonionRank.LowerBound.ThreeModeNullActivity

namespace OctonionRank

open Module

variable {F : Type*} [Field F] [CharP F 2] [IsAlgClosed F]

omit [IsAlgClosed F] in
theorem zorn_smooth_conic_recenter
    (p q z : Vec 8 F) (hp : zornNorm p = 0) (hq : zornNorm q = 0)
    (hpq : zornPolar p q = 1) (hpz : zornPolar p z = 0) (hqz : zornPolar q z = 0)
    (hz : zornNorm z = 1) (t s : Option F) (hts : t ≠ s) :
    let x := zornConicParameter p q z t
    let y := zornConicParameter p q z s
    ∃ k : F, k ≠ 0 ∧ zornNorm x = 0 ∧ zornNorm (k • y) = 0 ∧
      zornPolar x (k • y) = 1 ∧ zornPolar x z = 0 ∧ zornPolar (k • y) z = 0 := by
  dsimp only
  let x := zornConicParameter p q z t
  let y := zornConicParameter p q z s
  obtain ⟨h,hPair⟩ := zorn_conic_parameters_properties p q z hp hq hpq hpz hqz hz
  have hxy : zornPolar x y ≠ 0 := hPair t s hts
  refine ⟨(zornPolar x y)⁻¹,inv_ne_zero hxy,(h t).2.1,?_,?_,(h t).2.2,?_⟩
  · rw [zornNorm_smul,(h s).2.1,mul_zero]
  · rw [zornPolar_smul_right,inv_mul_cancel₀ hxy]
  · rw [zornPolar_smul_left,(h s).2.2,mul_zero]

omit [CharP F 2] [IsAlgClosed F] in
theorem zorn_smooth_conic_erasure_recenter
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (E : Finset (Fin 18))
    (p q z : Vec 8 F)
    (hE : ∀ i ∈ E, dot (d.a i) p = 0 ∧ dot (d.a i) q = 0 ∧ dot (d.a i) z = 0)
    (t s : Option F) (k : F) :
    ∀ i ∈ E, dot (d.a i) (zornConicParameter p q z t) = 0 ∧
      dot (d.a i) (k • zornConicParameter p q z s) = 0 ∧ dot (d.a i) z = 0 := by
  intro i hi
  have h (s : Option F) : dot (d.a i) (zornConicParameter p q z s) = 0 := by
    cases s with
    | none => exact (hE i hi).1
    | some s =>
      rw [dot_conic_parameter_some,(hE i hi).1,(hE i hi).2.1,(hE i hi).2.2]
      ring
  refine ⟨h t,?_,(hE i hi).2.2⟩
  change dotLinear (d.a i) (k • zornConicParameter p q z s) = 0
  rw [map_smul]
  change k • dot (d.a i) (zornConicParameter p q z s) = 0
  rw [h s,smul_zero]

theorem zorn_smooth_conic_frame_impossible
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (p q z : Vec 8 F) (hp : zornNorm p = 0) (hq : zornNorm q = 0) (hpq : zornPolar p q = 1)
    (hpz : zornPolar p z = 0) (hqz : zornPolar q z = 0) (hz : zornNorm z = 1)
    (E : Finset (Fin 18)) (hE : E.card = 6) (hERank : finrank F (labelSpan (F := F) d.a E) = 5)
    (hEzero : ∀ i ∈ E, dot (d.a i) p = 0 ∧ dot (d.a i) q = 0 ∧ dot (d.a i) z = 0)
    (hFiveA : ∀ I : Finset (Fin 18), I.card = 5 → finrank F (labelSpan (F := F) d.a I) = 5)
    (hFiveB : ∀ I : Finset (Fin 18), I.card = 5 → finrank F (labelSpan (F := F) d.b I) = 5)
    (hFiveC : ∀ I : Finset (Fin 18), I.card = 5 → finrank F (labelSpan (F := F) d.c I) = 5)
    (hNoA : ∀ x : Vec 8 F, x ≠ 0 → zornNorm x = 0 →
      (activeLabels d x).card ≠ 5 ∧ (activeLabels d x).card ≠ 6 ∧ (activeLabels d x).card ≠ 7)
    (hNoB : ∀ x : Vec 8 F, x ≠ 0 → zornNorm x = 0 →
      (activeVectorLabels d.b x).card ≠ 5 ∧ (activeVectorLabels d.b x).card ≠ 6 ∧
      (activeVectorLabels d.b x).card ≠ 7)
    (hNoC : ∀ x : Vec 8 F, x ≠ 0 → zornNorm x = 0 →
      (activeVectorLabels d.c x).card ≠ 5 ∧ (activeVectorLabels d.c x).card ≠ 6 ∧
      (activeVectorLabels d.c x).card ≠ 7)
    (hSmoothB : ∀ I : Finset (Fin 18), ZornSixLabelCircuit d.b I →
      ∀ x ∈ labelKernel d.b I, x ≠ 0 → zornNorm x = 0 →
        ∃ y ∈ labelKernel d.b I, zornPolar x y ≠ 0)
    (hSmoothC : ∀ I : Finset (Fin 18), ZornSixLabelCircuit d.c I →
      ∀ x ∈ labelKernel d.c I, x ≠ 0 → zornNorm x = 0 →
        ∃ y ∈ labelKernel d.c I, zornPolar x y ≠ 0) : False := by
  classical
  have hQuartic (u v : Vec 8 F) (hu : zornNorm u = 0) (hv : zornNorm v = 0)
      (huv : zornPolar u v = 1) (huz : zornPolar u z = 0) (hvz : zornPolar v z = 0)
      (hZero : ∀ i ∈ E, dot (d.a i) u = 0 ∧ dot (d.a i) v = 0 ∧ dot (d.a i) z = 0)
      (t : Option F) (ht : (conicZeroLabels d E u v z t).card = 4) : False :=
    zorn_smooth_conic_with_quartic_impossible d u v z hu hv huv huz hvz hz E hE hZero
      hFiveA hFiveB hFiveC hNoA hNoB hNoC hSmoothB hSmoothC t ht
  have hTwoShort (u v : Vec 8 F) (hu : zornNorm u = 0) (hv : zornNorm v = 0) (huv : zornPolar u v = 1)
      (huz : zornPolar u z = 0) (hvz : zornPolar v z = 0)
      (hZero : ∀ i ∈ E, dot (d.a i) u = 0 ∧ dot (d.a i) v = 0 ∧ dot (d.a i) z = 0)
      (hU : (activeLabels d u).card = 4) (hV : (activeLabels d v).card = 4) : False := by
    have hU0 : u ≠ 0 := by
      intro h
      simp [h,zornPolar] at huv
    have hSep (s : F) : v ≠ s • u := by
      intro h
      rw [h,zornPolar_smul_right,zornPolar_alternating,mul_zero] at huv
      exact zero_ne_one huv
    have hDis := zorn_short_pair_disjoint d hU0 hSep hU hV
    have hNoOther (t : F) (ht : t ≠ 0) :
        (activeLabels d (zornConicParameter u v z (some t))).card ≠ 4 := by
      intro h
      obtain ⟨hPar,hPair⟩ := zorn_conic_parameters_properties u v z hu hv huv huz hvz hz
      have h1 := hPair none (some t) (by simp)
      have h2 := hPair (some 0) (some t) (fun he => ht (Option.some.inj he).symm)
      have he : zornConicParameter u v z (some 0) = v := by simp [zornConicParameter]
      rw [he] at h2
      exact zorn_three_pairwise_nonorthogonal_shorts_impossible d u v _ hu hv (hPar (some t)).2.1
        (huv.symm ▸ one_ne_zero) h1 h2 hU hV h
    obtain ⟨t,ht⟩ := zorn_two_short_without_third_has_quartic d u v z hu hv huv huz hvz hz E hE hZero
      hU hV hDis hFiveA hNoA hNoB hNoOther
    exact hQuartic u v hu hv huv huz hvz hZero t ht
  by_cases hAny : ∃ t : Option F, (activeLabels d (zornConicParameter p q z t)).card = 4
  · obtain ⟨t,ht⟩ := hAny
    obtain ⟨s,hs⟩ : ∃ s : Option F, t ≠ s := by
      cases t with
      | none => exact ⟨some 0,by simp⟩
      | some x => exact ⟨none,by simp⟩
    let u := zornConicParameter p q z t
    obtain ⟨k,_,hu,hv,huv,huz,hvz⟩ := zorn_smooth_conic_recenter p q z hp hq hpq hpz hqz hz t s hs
    let v := k • zornConicParameter p q z s
    have hZero := zorn_smooth_conic_erasure_recenter d E p q z hEzero t s k
    by_cases hOther : ∃ a : F, (activeLabels d (zornConicParameter u v z (some a))).card = 4
    · obtain ⟨a,ha⟩ := hOther
      obtain ⟨μ,hμ,hu',hv',huv',huz',hvz'⟩ :=
        zorn_smooth_conic_recenter u v z hu hv huv huz hvz hz none (some a) (by simp)
      let v' := μ • zornConicParameter u v z (some a)
      have hV' : (activeLabels d v').card = 4 := by
        change (activeLabels d (μ • zornConicParameter u v z (some a))).card = _
        rw [activeLabels_scale_nonzero d μ hμ,ha]
      have hZero' := zorn_smooth_conic_erasure_recenter d E u v z hZero none (some a) μ
      exact hTwoShort u v' hu' hv' huv' huz' hvz' hZero' ht hV'
    · push Not at hOther
      by_cases h4 : ∃ a : F, (conicZeroLabels d E u v z (some a)).card = 4
      · obtain ⟨a,ha⟩ := h4
        exact hQuartic u v hu hv huv huz hvz hZero (some a) ha
      · push Not at h4
        exact zorn_one_short_without_quartic_impossible d u v z hu hv huv huz hvz hz E hE hERank
          hZero ht hNoA hOther h4
  · push Not at hAny
    by_cases h4 : ∃ t : Option F, (conicZeroLabels d E p q z t).card = 4
    · obtain ⟨t,ht⟩ := h4
      exact hQuartic p q hp hq hpq hpz hqz hEzero t ht
    · push Not at h4
      apply zorn_small_conic_roots_impossible d p q z hp hq hpq hpz hqz hz E hE hERank hEzero
      intro t
      by_cases ht : (conicZeroLabels d E p q z t).Nonempty
      · have hDegrees := zorn_conic_root_degrees d p q z hp hq hpq hpz hqz hz E hE hEzero hNoA t ht
        have h8 : (conicZeroLabels d E p q z t).card ≠ 8 := by
          intro h
          apply hAny t
          rw [conic_active_count_eq d E p q z hEzero t,hE,h]
        have hn := h4 t
        omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp ht,Finset.card_empty]
        exact Nat.zero_le _

theorem zorn_smooth_six_circuit_impossible
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (E : Finset (Fin 18))
    (hE : ZornSixLabelCircuit d.a E)
    (hSmooth : ∀ x ∈ labelKernel d.a E, x ≠ 0 → zornNorm x = 0 →
      ∃ y ∈ labelKernel d.a E, zornPolar x y ≠ 0)
    (hFiveA : ∀ I : Finset (Fin 18), I.card = 5 → finrank F (labelSpan (F := F) d.a I) = 5)
    (hFiveB : ∀ I : Finset (Fin 18), I.card = 5 → finrank F (labelSpan (F := F) d.b I) = 5)
    (hFiveC : ∀ I : Finset (Fin 18), I.card = 5 → finrank F (labelSpan (F := F) d.c I) = 5)
    (hNoA : ∀ x : Vec 8 F, x ≠ 0 → zornNorm x = 0 →
      (activeLabels d x).card ≠ 5 ∧ (activeLabels d x).card ≠ 6 ∧ (activeLabels d x).card ≠ 7)
    (hNoB : ∀ x : Vec 8 F, x ≠ 0 → zornNorm x = 0 →
      (activeVectorLabels d.b x).card ≠ 5 ∧ (activeVectorLabels d.b x).card ≠ 6 ∧
      (activeVectorLabels d.b x).card ≠ 7)
    (hNoC : ∀ x : Vec 8 F, x ≠ 0 → zornNorm x = 0 →
      (activeVectorLabels d.c x).card ≠ 5 ∧ (activeVectorLabels d.c x).card ≠ 6 ∧
      (activeVectorLabels d.c x).card ≠ 7)
    (hSmoothB : ∀ I : Finset (Fin 18), ZornSixLabelCircuit d.b I →
      ∀ x ∈ labelKernel d.b I, x ≠ 0 → zornNorm x = 0 →
        ∃ y ∈ labelKernel d.b I, zornPolar x y ≠ 0)
    (hSmoothC : ∀ I : Finset (Fin 18), ZornSixLabelCircuit d.c I →
      ∀ x ∈ labelKernel d.c I, x ≠ 0 → zornNorm x = 0 →
        ∃ y ∈ labelKernel d.c I, zornPolar x y ≠ 0) : False := by
  have hDim : finrank F (labelKernel d.a E) = 3 := by
    have h := labelKernel_finrank d.a E
    have hr := hE.2.1
    omega
  obtain ⟨p,q,z,hp,hq,hz,hp0,hq0,hz1,hpq,hpz,hqz,_⟩ :=
    zorn_exists_smooth_conic_frame (labelKernel d.a E) hDim hSmooth
  have hEzero (i : Fin 18) (hi : i ∈ E) :
      dot (d.a i) p = 0 ∧ dot (d.a i) q = 0 ∧ dot (d.a i) z = 0 :=
    ⟨(mem_labelKernel _ _ _).mp hp i hi,(mem_labelKernel _ _ _).mp hq i hi,
      (mem_labelKernel _ _ _).mp hz i hi⟩
  exact zorn_smooth_conic_frame_impossible d p q z hp0 hq0 hpq hpz hqz hz1
    E hE.1 hE.2.1 hEzero hFiveA hFiveB hFiveC hNoA hNoB hNoC hSmoothB hSmoothC

theorem zorn_six_wise_independent_of_smooth_circuit_conditions
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (hA : ZornFiveIndependentNoSingularSix d.a) (hB : ZornFiveIndependentNoSingularSix d.b)
    (hC : ZornFiveIndependentNoSingularSix d.c)
    (hSmoothA : ∀ I : Finset (Fin 18), ZornSixLabelCircuit d.a I →
      ∀ x ∈ labelKernel d.a I, x ≠ 0 → zornNorm x = 0 →
        ∃ y ∈ labelKernel d.a I, zornPolar x y ≠ 0)
    (hSmoothB : ∀ I : Finset (Fin 18), ZornSixLabelCircuit d.b I →
      ∀ x ∈ labelKernel d.b I, x ≠ 0 → zornNorm x = 0 →
        ∃ y ∈ labelKernel d.b I, zornPolar x y ≠ 0)
    (hSmoothC : ∀ I : Finset (Fin 18), ZornSixLabelCircuit d.c I →
      ∀ x ∈ labelKernel d.c I, x ≠ 0 → zornNorm x = 0 →
        ∃ y ∈ labelKernel d.c I, zornPolar x y ≠ 0)
    (I : Finset (Fin 18)) (hI : I.card = 6) : finrank F (labelSpan (F := F) d.a I) = 6 := by
  classical
  have hCap : finrank F (labelSpan (F := F) d.a I) ≤ 6 := by
    have he : Set.range (fun i : I => d.a i.1) = d.a '' (I : Set (Fin 18)) := by
      ext v
      exact ⟨fun ⟨i,hi⟩ => ⟨i.1,i.2,hi⟩,fun ⟨i,hi,he⟩ => ⟨⟨i,hi⟩,he⟩⟩
    rw [labelSpan,← he]
    exact (finrank_range_le_card _).trans_eq ((Fintype.card_coe I).trans hI)
  by_contra hn
  have hLarge (i : Fin 18) (hi : i ∈ I) : finrank F (labelSpan (F := F) d.a (I.erase i)) = 5 := by
    apply hA.five
    rw [Finset.card_erase_of_mem hi,hI]
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < I.card by omega)
  have hLe := Submodule.finrank_mono (labelSpan_mono (F := F) d.a (Finset.erase_subset i I))
  rw [hLarge i hi] at hLe
  have hCirc : ZornSixLabelCircuit d.a I := ⟨hI,by omega,hLarge⟩
  obtain ⟨hNoA,hNoB,hNoC⟩ := zorn_exclude_null_activities_all_modes d hA hB hC
  exact zorn_smooth_six_circuit_impossible d I hCirc (hSmoothA I hCirc)
    hA.five hB.five hC.five hNoA hNoB hNoC hSmoothB hSmoothC

end OctonionRank
