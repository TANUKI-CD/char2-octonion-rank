import OctonionRank.LowerBound.SixWiseFlatBasics

/-! Incidence of four-active inputs in two different modes. A nonzero null first input and a
third input with nonzero contraction have at most a line of common second annihilators. For
four-active inputs this forces the union of their supports to carry rank at least seven in the
remaining mode, so two such supports in different modes meet in exactly one label. -/

namespace OctonionRank

namespace SixWiseFlat

open Module

variable {F : Type*} [Field F]

theorem dot_comm' (a x : Vec 8 F) : dot a x = dot x a := by
  simp only [dot, mul_comm]

/-- The trilinear form in terms of the three coefficient families. -/
theorem zorn_dot_expand {r : ℕ} (d : Decomposition (zornTensor : Tensor 8 8 8 F) r)
    (x y z : Vec 8 F) :
    dot (zorn x y) z = ∑ t, dot (d.a t) x * dot (d.b t) y * dot (d.c t) z := by
  rw [← eval_zornTensor, d.eval_eq]
  change ∑ o, (∑ t, dot (d.a t) x * dot (d.b t) y * d.c t o) * z o = _
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  change _ = dot (d.a t) x * dot (d.b t) y * ∑ o, d.c t o * z o
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun o _ => by ring

theorem dot_map_eq_dot_dual (f : Vec 8 F →ₗ[F] Vec 8 F) (u z : Vec 8 F) :
    dot (f u) z = dot u (fun i => dot (f (Pi.single i 1)) z) := by
  have hu : u = ∑ i, u i • (Pi.single i (1 : F) : Vec 8 F) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hu]
  rw [map_sum]
  simp only [map_smul]
  change ∑ o, (∑ i, u i • f (Pi.single i 1)) o * z o =
    ∑ i, u i * ∑ o, f (Pi.single i 1) o * z o
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun o _ => by ring

/-- In the standard frame, the common second annihilators of the first idempotent and a third
input with nonzero contraction lie on a line. -/
theorem zorn_frame_kernel_line (z : Vec 8 F)
    (hz : z 0 ≠ 0 ∨ z 1 ≠ 0 ∨ z 2 ≠ 0 ∨ z 3 ≠ 0) :
    ∃ v : Vec 8 F, ∀ w : Vec 8 F, zorn (Pi.single 0 1) w = 0 →
      (∀ x, dot (zorn x w) z = 0) → ∃ c : F, w = c • v := by
  have key (w : Vec 8 F) (hw : zorn (Pi.single 0 1) w = 0) (hx : ∀ x, dot (zorn x w) z = 0) :
      w 0 = 0 ∧ w 1 = 0 ∧ w 2 = 0 ∧ w 3 = 0 ∧
      w 4 * z 0 + w 7 * z 1 = 0 ∧ w 5 * z 0 + w 7 * z 2 = 0 ∧ w 6 * z 0 + w 7 * z 3 = 0 ∧
      w 6 * z 2 - w 5 * z 3 = 0 ∧ w 4 * z 3 - w 6 * z 1 = 0 ∧ w 5 * z 1 - w 4 * z 2 = 0 := by
    have h0 : w 0 = 0 := by simpa [zorn, Pi.single_apply] using congrFun hw 0
    have h1 : w 1 = 0 := by simpa [zorn, Pi.single_apply] using congrFun hw 1
    have h2 : w 2 = 0 := by simpa [zorn, Pi.single_apply] using congrFun hw 2
    have h3 : w 3 = 0 := by simpa [zorn, Pi.single_apply] using congrFun hw 3
    have e1 := hx (Pi.single 1 1)
    have e2 := hx (Pi.single 2 1)
    have e3 := hx (Pi.single 3 1)
    have e4 := hx (Pi.single 4 1)
    have e5 := hx (Pi.single 5 1)
    have e6 := hx (Pi.single 6 1)
    simp [zorn, dot, Fin.sum_univ_succ, h0, h1, h2, h3] at e1 e2 e3 e4 e5 e6
    refine ⟨h0, h1, h2, h3, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · linear_combination e1
    · linear_combination e2
    · linear_combination e3
    · linear_combination e4
    · linear_combination e5
    · linear_combination e6
  by_cases hz0 : z 0 = 0
  · refine ⟨![0, 0, 0, 0, z 1, z 2, z 3, 0], fun w hw hx => ?_⟩
    obtain ⟨h0, h1, h2, h3, e1, e2, e3, e4, e5, e6⟩ := key w hw hx
    have hw7 : w 7 = 0 := by
      rcases hz with h | h | h | h
      · exact absurd hz0 h
      · exact (mul_eq_zero.mp (by linear_combination e1 - w 4 * hz0)).resolve_right h
      · exact (mul_eq_zero.mp (by linear_combination e2 - w 5 * hz0)).resolve_right h
      · exact (mul_eq_zero.mp (by linear_combination e3 - w 6 * hz0)).resolve_right h
    by_cases hz1 : z 1 = 0
    · by_cases hz2 : z 2 = 0
      · have hz3 : z 3 ≠ 0 := by
          rcases hz with h | h | h | h
          · exact absurd hz0 h
          · exact absurd hz1 h
          · exact absurd hz2 h
          · exact h
        refine ⟨w 6 / z 3, ?_⟩
        have hw4 : w 4 = 0 :=
          (mul_eq_zero.mp (by linear_combination e5 + w 6 * hz1)).resolve_right hz3
        have hw5 : w 5 = 0 :=
          (mul_eq_zero.mp (by linear_combination -e4 + w 6 * hz2)).resolve_right hz3
        funext i
        fin_cases i
        all_goals simp [h0, h1, h2, h3, hw4, hw5, hw7, hz1, hz2]
        all_goals field_simp
      · refine ⟨w 5 / z 2, ?_⟩
        have hw4 : w 4 = 0 :=
          (mul_eq_zero.mp (by linear_combination -e6 + w 5 * hz1)).resolve_right hz2
        funext i
        fin_cases i
        all_goals simp [h0, h1, h2, h3, hw4, hw7, hz1]
        all_goals field_simp
        all_goals linear_combination e4
    · refine ⟨w 4 / z 1, ?_⟩
      funext i
      fin_cases i
      all_goals simp [h0, h1, h2, h3, hw7]
      all_goals field_simp
      all_goals first | linear_combination e6 | linear_combination -e5
  · refine ⟨![0, 0, 0, 0, -z 1, -z 2, -z 3, z 0], fun w hw hx => ?_⟩
    obtain ⟨h0, h1, h2, h3, e1, e2, e3, -, -, -⟩ := key w hw hx
    refine ⟨w 7 / z 0, ?_⟩
    funext i
    fin_cases i
    all_goals simp [h0, h1, h2, h3]
    all_goals field_simp
    all_goals first | linear_combination e1 | linear_combination e2 | linear_combination e3

/-- A nonzero null first input and a third input with nonzero contraction have at most a line
of common second annihilators. -/
theorem zorn_null_kernel_meet_line {x z : Vec 8 F} (hx : x ≠ 0) (hxq : zornNorm x = 0)
    (hc : ∃ w, dot (zorn x w) z ≠ 0) :
    ∃ v : Vec 8 F, ∀ w : Vec 8 F, zorn x w = 0 → (∀ x', dot (zorn x' w) z = 0) →
      ∃ c : F, w = c • v := by
  let e : Vec 8 F := Pi.single 0 1
  have he : e ≠ 0 := by
    intro h
    have hh := congrFun h 0
    simp [e] at hh
  have heq : zornNorm e = 0 := by simp [e, zornNorm]
  obtain ⟨g, hg⟩ := zorn_autotopy_maps_null he hx heq hxq
  let z' : Vec 8 F := fun i => dot (g.output (Pi.single i 1)) z
  have hz' (u : Vec 8 F) : dot (g.output u) z = dot u z' :=
    dot_map_eq_dot_dual g.output.toLinearMap u z
  have hnz : z' 0 ≠ 0 ∨ z' 1 ≠ 0 ∨ z' 2 ≠ 0 ∨ z' 3 ≠ 0 := by
    by_contra! h
    obtain ⟨w, hw⟩ := hc
    apply hw
    rw [← g.second.apply_symm_apply w, ← hg, g.law, hz']
    simp [e, zorn, dot, Fin.sum_univ_succ, h.1, h.2.1, h.2.2.1, h.2.2.2]
  obtain ⟨v0, hv0⟩ := zorn_frame_kernel_line z' hnz
  refine ⟨g.second v0, fun w hw hzw => ?_⟩
  have h1 : zorn e (g.second.symm w) = 0 := by
    apply g.output.injective
    rw [← g.law, hg, g.second.apply_symm_apply, hw, map_zero]
  have h2 : ∀ x0, dot (zorn x0 (g.second.symm w)) z' = 0 := by
    intro x0
    rw [← hz', ← g.law, g.second.apply_symm_apply]
    exact hzw _
  obtain ⟨c, hc⟩ := hv0 _ h1 h2
  refine ⟨c, ?_⟩
  rw [← g.second.apply_symm_apply w, hc, map_smul]

theorem finrank_le_one_of_line {W : Submodule F (Vec 8 F)} {v : Vec 8 F}
    (h : ∀ w ∈ W, ∃ c : F, w = c • v) : finrank F W ≤ 1 := by
  have hle : W ≤ Submodule.span F {v} := by
    intro w hw
    obtain ⟨c, rfl⟩ := h w hw
    exact Submodule.smul_mem _ c (Submodule.subset_span rfl)
  exact (Submodule.finrank_mono hle).trans ((finrank_span_le_card ({v} : Set (Vec 8 F))).trans (by simp))

theorem labelSpan_relation_zero {r : ℕ} (v : Fin r → Vec 8 F) (C : Finset (Fin r))
    (hC : finrank F (labelSpan (F := F) v C) = C.card) (l : Fin r → F)
    (h : ∑ t ∈ C, l t • v t = 0) : ∀ t ∈ C, l t = 0 := by
  have hli := (linearIndependent_labelSpan_card v C).mpr hC.symm
  intro t ht
  have h' : ∑ i : C, l i.1 • v i.1 = 0 := by
    rw [Finset.sum_coe_sort C (fun i => l i • v i)]
    exact h
  exact Fintype.linearIndependent_iff.mp hli (fun i => l i.1) h' ⟨t, ht⟩

section ShortPairs

variable (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)

theorem zorn_second_regular_active_card_lower {y : Vec 8 F} (hq : zornNorm y ≠ 0) :
    8 ≤ (activeVectorLabels d.b y).card := by
  let G := zornCycle (zornCycle d)
  have hA : activeLabels G y = activeVectorLabels d.b y := by
    rw [activeLabels, show G.a = d.b from funext (zornCycle_cycle_a d)]
  rw [← hA]
  exact zorn_regular_active_card_lower G hq

theorem zorn_third_regular_active_card_lower {z : Vec 8 F} (hq : zornNorm z ≠ 0) :
    8 ≤ (activeVectorLabels d.c z).card := by
  let D := zornCycle d
  have hA : activeLabels D (zornOutputCycleInputEquiv z) = activeVectorLabels d.c z :=
    activeVectorLabels_of_dot d.c D.a zornOutputCycleInputEquiv (zornCycle_dot_a d) z
  rw [← hA]
  exact zorn_regular_active_card_lower D (by rwa [zorn_output_cycle_input_equiv_norm])

theorem zorn_first_null_of_card_lt {x : Vec 8 F} (h : (activeLabels d x).card < 8) :
    zornNorm x = 0 := by
  by_contra hq
  have := zorn_regular_active_card_lower d hq
  omega

theorem zorn_second_null_of_card_lt {y : Vec 8 F} (h : (activeVectorLabels d.b y).card < 8) :
    zornNorm y = 0 := by
  by_contra hq
  have := zorn_second_regular_active_card_lower d hq
  omega

theorem zorn_third_null_of_card_lt {z : Vec 8 F} (h : (activeVectorLabels d.c z).card < 8) :
    zornNorm z = 0 := by
  by_contra hq
  have := zorn_third_regular_active_card_lower d hq
  omega

/-- A four-active first input and a four-active third input with meeting supports: the union of
the supports has second rank at least seven. -/
theorem zorn_short_first_third_union_rank (hS : ZornSixWise d) {x z : Vec 8 F}
    (hx : x ≠ 0) (hX : (activeLabels d x).card = 4)
    (_hZ : (activeVectorLabels d.c z).card = 4)
    (hMeet : (activeLabels d x ∩ activeVectorLabels d.c z).Nonempty) :
    7 ≤ finrank F (labelSpan (F := F) d.b (activeLabels d x ∪ activeVectorLabels d.c z)) := by
  classical
  have hxq := zorn_first_null_of_card_lt d (x := x) (by omega)
  let A := activeLabels d x
  let D := activeVectorLabels d.c z
  have hc : ∃ w, dot (zorn x w) z ≠ 0 := by
    by_contra! hall
    let u : Vec 8 F := ∑ t, (dot (d.a t) x * dot (d.c t) z) • d.b t
    have hu : u = 0 := by
      funext i
      have h := hall (Pi.single i 1)
      rw [zorn_dot_expand d] at h
      change u i = 0
      rw [← h]
      simp [u, dot, Finset.sum_apply, Pi.single_apply]
      refine Finset.sum_congr rfl fun t _ => ?_
      ring
    have hu' : ∑ t ∈ A ∩ D, (dot (d.a t) x * dot (d.c t) z) • d.b t = 0 := by
      rw [← hu]
      refine Finset.sum_subset (Finset.subset_univ _) fun t _ ht => ?_
      rcases not_and_or.mp (fun h => ht (Finset.mem_inter.mpr h)) with h | h
      · rw [show dot (d.a t) x = 0 by simpa [A, mem_activeLabels] using h, zero_mul, zero_smul]
      · rw [show dot (d.c t) z = 0 by simpa [D, mem_activeVectorLabels] using h, mul_zero,
          zero_smul]
    have hCard : (A ∩ D).card ≤ 6 :=
      (Finset.card_le_card Finset.inter_subset_left).trans (by rw [hX]; omega)
    have hrk := finrank_labelSpan_eq_card d.b (fun I hI => (hS I hI).2.1) hCard
    obtain ⟨t, ht⟩ := hMeet
    have h0 := labelSpan_relation_zero d.b (A ∩ D) hrk _ hu' t ht
    obtain ⟨htA, htD⟩ := Finset.mem_inter.mp ht
    exact mul_ne_zero ((mem_activeLabels d x t).mp htA) ((mem_activeVectorLabels d.c z t).mp htD) h0
  obtain ⟨v, hv⟩ := zorn_null_kernel_meet_line hx hxq hc
  have hK : finrank F (labelKernel d.b (A ∪ D)) ≤ 1 := by
    apply finrank_le_one_of_line (v := v)
    intro w hw
    have hb : ∀ t ∈ A ∪ D, dot (d.b t) w = 0 := (mem_labelKernel _ _ _).mp hw
    apply hv w
    · rw [← eval_zornTensor, d.eval_eq]
      funext o
      apply Finset.sum_eq_zero
      intro t _
      by_cases ht : t ∈ A
      · rw [hb t (Finset.mem_union_left _ ht), mul_zero, zero_mul]
      · rw [show dot (d.a t) x = 0 by simpa [A, mem_activeLabels] using ht, zero_mul, zero_mul]
    · intro x'
      rw [zorn_dot_expand d]
      apply Finset.sum_eq_zero
      intro t _
      by_cases ht : t ∈ D
      · rw [hb t (Finset.mem_union_right _ ht), mul_zero, zero_mul]
      · rw [show dot (d.c t) z = 0 by simpa [D, mem_activeVectorLabels] using ht, mul_zero]
  have hk := labelKernel_finrank d.b (A ∪ D)
  change 7 ≤ finrank F (labelSpan (F := F) d.b (A ∪ D))
  omega

theorem zorn_short_first_third_meet_card (hS : ZornSixWise d) {x z : Vec 8 F}
    (hx : x ≠ 0) (hX : (activeLabels d x).card = 4)
    (hZ : (activeVectorLabels d.c z).card = 4)
    (hMeet : (activeLabels d x ∩ activeVectorLabels d.c z).Nonempty) :
    (activeLabels d x ∩ activeVectorLabels d.c z).card = 1 := by
  classical
  have h7 := zorn_short_first_third_union_rank d hS hx hX hZ hMeet
  have hle := finrank_labelSpan_le_card (F := F) d.b (activeLabels d x ∪ activeVectorLabels d.c z)
  have hu := Finset.card_union_add_card_inter (activeLabels d x) (activeVectorLabels d.c z)
  have hpos := Finset.card_pos.mpr hMeet
  omega

variable [CharP F 2] [IsAlgClosed F]

/-- Four-active inputs in the first and second modes have supports meeting in one label. -/
theorem zorn_short_first_second_meet (hS : ZornSixWise d) {x y : Vec 8 F}
    (hx : x ≠ 0) (hy : y ≠ 0) (hX : (activeLabels d x).card = 4)
    (hY : (activeVectorLabels d.b y).card = 4) :
    (activeLabels d x ∩ activeVectorLabels d.b y).card = 1 ∧
      7 ≤ finrank F (labelSpan (F := F) d.c (activeLabels d x ∪ activeVectorLabels d.b y)) := by
  classical
  have hxq := zorn_first_null_of_card_lt d (x := x) (by omega)
  have hyq := zorn_second_null_of_card_lt d (y := y) (by omega)
  have hMeet : (activeLabels d x ∩ activeVectorLabels d.b y).Nonempty := by
    rw [← Finset.not_disjoint_iff_nonempty_inter]
    exact zorn_opposite_short_supports_intersect d hx hy hxq hyq hX hY
  let G := zornCycle (zornCycle d)
  have hGa : activeLabels G y = activeVectorLabels d.b y := by
    rw [activeLabels, show G.a = d.b from funext (zornCycle_cycle_a d)]
  have hGc : activeVectorLabels G.c (zornOutputCycleInputEquiv x) = activeLabels d x :=
    activeVectorLabels_of_dot d.a G.c zornOutputCycleInputEquiv
      (fun i x => by rw [zornCycle_dot_c, zornCycle_b]) x
  have hGb (S : Finset (Fin 18)) :
      finrank F (labelSpan (F := F) G.b S) = finrank F (labelSpan (F := F) d.c S) :=
    finrank_labelSpan_of_dot d.c G.b zornOutputCycleInputEquiv
      (fun i x => by rw [show G.b i = (zornCycle d).a i from zornCycle_b _ i, zornCycle_dot_a]) S
  have hMeet' : (activeLabels G y ∩ activeVectorLabels G.c (zornOutputCycleInputEquiv x)).Nonempty := by
    rw [hGa, hGc, Finset.inter_comm]
    exact hMeet
  have h1 := zorn_short_first_third_meet_card G hS.cycle.cycle hy (by rw [hGa]; exact hY)
    (by rw [hGc]; exact hX) hMeet'
  have h2 := zorn_short_first_third_union_rank G hS.cycle.cycle hy (by rw [hGa]; exact hY)
    (by rw [hGc]; exact hX) hMeet'
  rw [hGa, hGc, Finset.inter_comm] at h1
  rw [hGa, hGc, hGb, Finset.union_comm] at h2
  exact ⟨h1, h2⟩

/-- Four-active inputs in the first and third modes have supports meeting in one label. -/
theorem zorn_short_first_third_meet (hS : ZornSixWise d) {x z : Vec 8 F}
    (hx : x ≠ 0) (hz : z ≠ 0) (hX : (activeLabels d x).card = 4)
    (hZ : (activeVectorLabels d.c z).card = 4) :
    (activeLabels d x ∩ activeVectorLabels d.c z).card = 1 ∧
      7 ≤ finrank F (labelSpan (F := F) d.b (activeLabels d x ∪ activeVectorLabels d.c z)) := by
  classical
  let D := zornCycle d
  have hDa : activeLabels D (zornOutputCycleInputEquiv z) = activeVectorLabels d.c z :=
    activeVectorLabels_of_dot d.c D.a zornOutputCycleInputEquiv (zornCycle_dot_a d) z
  have hDb : activeVectorLabels D.b x = activeLabels d x := by
    rw [show D.b = d.a from funext (zornCycle_b d)]
    rfl
  have hz' := zornOutputCycleInputEquiv_ne_zero hz
  have hzq := zorn_third_null_of_card_lt d (z := z) (by omega)
  have hxq := zorn_first_null_of_card_lt d (x := x) (by omega)
  have hMeet : (activeLabels d x ∩ activeVectorLabels d.c z).Nonempty := by
    have h := zorn_opposite_short_supports_intersect D hz' hx
      ((zorn_output_cycle_input_equiv_norm z).trans hzq) hxq (by rw [hDa]; exact hZ)
      (by rw [hDb]; exact hX)
    rw [hDa, hDb, Finset.not_disjoint_iff_nonempty_inter, Finset.inter_comm] at h
    exact h
  exact ⟨zorn_short_first_third_meet_card d hS hx hX hZ hMeet,
    zorn_short_first_third_union_rank d hS hx hX hZ hMeet⟩

/-- Four-active inputs in the second and third modes have supports meeting in one label. -/
theorem zorn_short_second_third_meet (hS : ZornSixWise d) {y z : Vec 8 F}
    (hy : y ≠ 0) (hz : z ≠ 0) (hY : (activeVectorLabels d.b y).card = 4)
    (hZ : (activeVectorLabels d.c z).card = 4) :
    (activeVectorLabels d.b y ∩ activeVectorLabels d.c z).card = 1 ∧
      7 ≤ finrank F (labelSpan (F := F) d.a (activeVectorLabels d.b y ∪
        activeVectorLabels d.c z)) := by
  classical
  let D := zornCycle d
  have hDa : activeLabels D (zornOutputCycleInputEquiv z) = activeVectorLabels d.c z :=
    activeVectorLabels_of_dot d.c D.a zornOutputCycleInputEquiv (zornCycle_dot_a d) z
  have hDc : activeVectorLabels D.c (zornOutputCycleInputEquiv y) = activeVectorLabels d.b y :=
    activeVectorLabels_of_dot d.b D.c zornOutputCycleInputEquiv (zornCycle_dot_c d) y
  have hDb : D.b = d.a := funext (zornCycle_b d)
  have h := zorn_short_first_third_meet D hS.cycle (zornOutputCycleInputEquiv_ne_zero hz)
    (zornOutputCycleInputEquiv_ne_zero hy) (by rw [hDa]; exact hZ) (by rw [hDc]; exact hY)
  rw [hDa, hDc, hDb, Finset.inter_comm, Finset.union_comm] at h
  exact h

end ShortPairs

end SixWiseFlat

end OctonionRank
