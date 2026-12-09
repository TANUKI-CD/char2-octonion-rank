import OctonionRank.LowerBound.SingularSixCircuitTransport
import OctonionRank.LowerBound.SingularThreeGaleConciseness
import OctonionRank.Statements.ExclusionStatements

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

section Transport

variable {r : ℕ}

theorem labelKernel_map_of_eval_zero_iff (u v : Fin r → Vec 8 F) (e : Vec 8 F ≃ₗ[F] Vec 8 F)
    (hEval : ∀ x i, dot (u i) x = 0 ↔ dot (v i) (e x) = 0) (S : Finset (Fin r)) :
    (labelKernel u S).map e.toLinearMap = labelKernel v S := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (mem_labelKernel v S _).mpr (fun i hi => (hEval x i).mp ((mem_labelKernel u S _).mp hx i hi))
  · intro hy
    refine ⟨e.symm y,(mem_labelKernel u S _).mpr (fun i hi => (hEval _ _).mpr ?_),e.apply_symm_apply y⟩
    rw [e.apply_symm_apply]
    exact (mem_labelKernel v S _).mp hy i hi

theorem finrank_labelSpan_of_eval_zero_iff (u v : Fin r → Vec 8 F) (e : Vec 8 F ≃ₗ[F] Vec 8 F)
    (hEval : ∀ x i, dot (u i) x = 0 ↔ dot (v i) (e x) = 0) (S : Finset (Fin r)) :
    finrank F (labelSpan (F := F) v S) = finrank F (labelSpan (F := F) u S) := by
  have hu := labelKernel_finrank u S
  have hv := labelKernel_finrank v S
  rw [← labelKernel_map_of_eval_zero_iff u v e hEval,LinearEquiv.finrank_map_eq] at hv
  omega

/-- A label-preserving isometric change of mode coordinates preserves six-circuits with totally
singular annihilators. -/
theorem singular_six_circuit_transport (u v : Fin r → Vec 8 F) (e : Vec 8 F ≃ₗ[F] Vec 8 F)
    (hEval : ∀ x i, dot (u i) x = 0 ↔ dot (v i) (e x) = 0)
    (hNorm : ∀ x, zornNorm (e x) = zornNorm x) (S : Finset (Fin r))
    (h : ZornSixLabelCircuit u S ∧ TotallySingular (labelKernel u S)) :
    ZornSixLabelCircuit v S ∧ TotallySingular (labelKernel v S) := by
  have hR := finrank_labelSpan_of_eval_zero_iff u v e hEval
  refine ⟨⟨h.1.1,(hR S).trans h.1.2.1,fun i hi => (hR _).trans (h.1.2.2 i hi)⟩,?_⟩
  intro y hy
  rw [← labelKernel_map_of_eval_zero_iff u v e hEval] at hy
  obtain ⟨x,hx,rfl⟩ := hy
  exact (hNorm x).trans (h.2 x hx)

variable (d : Decomposition (zornTensor : Tensor 8 8 8 F) r)

theorem zorn_cycle_eval_c (x : Vec 8 F) (i : Fin r) :
    dot (d.c i) x = 0 ↔
      dot ((d.toZornTrilinear.swapSecondThird.swapFirstSecond.toCoordinate).a i)
        (zornOutputCycleInputEquiv x) = 0 := by
  have h := Finset.ext_iff.mp (zorn_cycle_output_to_first_supports d 0 0 x).1 i
  rw [mem_activeLabels,mem_activeVectorLabels] at h
  change dot (d.c i) x = 0 ↔ dot (d.toZornTrilinear.swapSecondThird.swapFirstSecond.toCoordinate.a i)
    (zornConjugate (polarDualCoordinates x)) = 0
  simpa only [not_ne_iff] using not_congr h.symm

theorem zorn_cycle_eval_a (x : Vec 8 F) (i : Fin r) :
    dot (d.a i) x = 0 ↔
      dot ((d.toZornTrilinear.swapSecondThird.swapFirstSecond.toCoordinate).b i)
        ((LinearEquiv.refl F (Vec 8 F)) x) = 0 := by
  have h := Finset.ext_iff.mp (zorn_cycle_output_to_first_supports d x 0 0).2.1 i
  rw [mem_activeVectorLabels,mem_activeLabels] at h
  simpa only [LinearEquiv.refl_apply,not_ne_iff] using not_congr h.symm

theorem zorn_cycle_eval_b (x : Vec 8 F) (i : Fin r) :
    dot (d.b i) x = 0 ↔
      dot ((d.toZornTrilinear.swapSecondThird.swapFirstSecond.toCoordinate).c i)
        (zornOutputCycleInputEquiv.symm x) = 0 := by
  have h := Finset.ext_iff.mp (zorn_cycle_output_to_first_supports d 0 x 0).2.2 i
  rw [mem_activeVectorLabels,mem_activeVectorLabels] at h
  change dot (d.b i) x = 0 ↔ dot (d.toZornTrilinear.swapSecondThird.swapFirstSecond.toCoordinate.c i)
    (polarDualCoordinates (zornConjugate x)) = 0
  simpa only [not_ne_iff] using not_congr h.symm

theorem zorn_cycle_cycle_a :
    ((d.toZornTrilinear.swapSecondThird.swapFirstSecond.toCoordinate).toZornTrilinear.swapSecondThird.swapFirstSecond.toCoordinate).a
      = d.b := by
  funext i
  change polarDualCoordinates (zornConjugate (zornConjugate (polarDualCoordinates (d.b i)))) = d.b i
  rw [zornConjugate_involutive,polarDualCoordinates_involutive]

theorem zorn_conjugate_dot (c z : Vec 8 F) : dot (zornConjugate c) (zornConjugate z) = dot c z := by
  simp [dot,zornConjugate,Fin.sum_univ_succ]
  ring

theorem zorn_conjugate_polar_dual_dot (a x : Vec 8 F) :
    dot (polarDualCoordinates (zornConjugate (polarDualCoordinates a))) (zornConjugate x) = dot a x := by
  simp [dot,zornConjugate,polarDualCoordinates,Fin.sum_univ_succ]
  ring

theorem zorn_swap_second_third_eval_a (x : Vec 8 F) (i : Fin r) :
    dot (d.a i) x = 0 ↔
      dot ((d.toZornTrilinear.swapSecondThird.toCoordinate).a i)
        ((LinearEquiv.ofInvolutive zornConjugateLinear zornConjugate_involutive) x) = 0 := by
  change dot (d.a i) x = 0 ↔
    dot (polarDualCoordinates (zornConjugate (polarDualCoordinates (d.a i)))) (zornConjugate x) = 0
  rw [zorn_conjugate_polar_dual_dot]

theorem zorn_swap_first_second_eval_c (x : Vec 8 F) (i : Fin r) :
    dot (d.c i) x = 0 ↔
      dot ((d.toZornTrilinear.swapFirstSecond.toCoordinate).c i)
        ((LinearEquiv.ofInvolutive zornConjugateLinear zornConjugate_involutive) x) = 0 := by
  change dot (d.c i) x = 0 ↔ dot (zornConjugate (d.c i)) (zornConjugate x) = 0
  rw [zorn_conjugate_dot]

theorem zorn_swap_first_second_eval_a (x : Vec 8 F) (i : Fin r) :
    dot (d.a i) x = 0 ↔
      dot ((d.toZornTrilinear.swapFirstSecond.toCoordinate).b i)
        ((LinearEquiv.ofInvolutive zornConjugateLinear zornConjugate_involutive) x) = 0 := by
  change dot (d.a i) x = 0 ↔
    dot (polarDualCoordinates (zornConjugate (polarDualCoordinates (d.a i)))) (zornConjugate x) = 0
  rw [zorn_conjugate_polar_dual_dot]

end Transport

/-- Five-wise independence of first coefficients transports to all three modes. -/
theorem zorn_five_wise_all_modes (h5 : ZornNoFiveCircuit F)
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) :
    (∀ S : Finset (Fin 18), S.card = 5 → finrank F (labelSpan (F := F) d.a S) = 5) ∧
    (∀ S : Finset (Fin 18), S.card = 5 → finrank F (labelSpan (F := F) d.b S) = 5) ∧
    (∀ S : Finset (Fin 18), S.card = 5 → finrank F (labelSpan (F := F) d.c S) = 5) := by
  let D := d.toZornTrilinear.swapSecondThird.swapFirstSecond.toCoordinate
  let G := D.toZornTrilinear.swapSecondThird.swapFirstSecond.toCoordinate
  have hG : G.a = d.b := zorn_cycle_cycle_a d
  refine ⟨h5 d,fun S hS => hG ▸ h5 G S hS,fun S hS => ?_⟩
  rw [← finrank_labelSpan_of_eval_zero_iff d.c D.a _ (zorn_cycle_eval_c d) S]
  exact h5 D S hS

theorem zorn_six_circuit_labelKernel_finrank {r : ℕ} (v : Fin r → Vec 8 F) (S : Finset (Fin r))
    (hS : ZornSixLabelCircuit v S) : finrank F (labelKernel v S) = 3 := by
  have h := labelKernel_finrank v S
  rw [hS.2.1] at h
  omega

/-- The labels active on the totally singular annihilator of a six-circuit are exactly the other
twelve labels. -/
theorem zorn_singular_six_circuit_support (h12 : ZornSingularThreeUsesTwelve F)
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (S : Finset (Fin 18))
    (hS : ZornSixLabelCircuit d.a S) (hWN : TotallySingular (labelKernel d.a S)) :
    subspaceSupport d.a (labelKernel d.a S) = Finset.univ \ S := by
  have hSub := subspaceSupport_labelKernel_subset d.a S
  have hLo := h12 d _ (zorn_six_circuit_labelKernel_finrank d.a S hS) hWN
  apply Finset.eq_of_subset_of_card_le hSub
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,hS.1]
  exact hLo

theorem zorn_singular_six_circuit_opposing_ranks [Infinite F] (h12 : ZornSingularThreeUsesTwelve F)
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (S : Finset (Fin 18))
    (hS : ZornSixLabelCircuit d.a S) (hWN : TotallySingular (labelKernel d.a S)) :
    (finrank F (labelSpan (F := F) d.b (Finset.univ \ S)) = 7 ∧
      finrank F (labelSpan (F := F) d.c (Finset.univ \ S)) = 7) ∨
    (finrank F (labelSpan (F := F) d.b (Finset.univ \ S)) = 7 ∧
      finrank F (labelSpan (F := F) d.c (Finset.univ \ S)) = 8) ∨
    (finrank F (labelSpan (F := F) d.b (Finset.univ \ S)) = 8 ∧
      finrank F (labelSpan (F := F) d.c (Finset.univ \ S)) = 7) := by
  have hSupp := zorn_singular_six_circuit_support h12 d S hS hWN
  have hCard : (subspaceSupport d.a (labelKernel d.a S)).card = 12 := by
    rw [hSupp,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,hS.1]
  have h := zorn_twelve_label_singular_three_opposing_ranks d _
    (zorn_six_circuit_labelKernel_finrank d.a S hS) hWN hCard
  rw [hSupp] at h
  exact h

variable (F) in
/-- The remaining mixed-rank exclusion for a totally singular six-circuit: the opposing ranks
`(7,8)` on the twelve local labels are impossible. -/
def ZornNoMixedSingularSixCircuit : Prop :=
  ∀ (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (S : Finset (Fin 18)),
    ZornSixLabelCircuit d.a S → TotallySingular (labelKernel d.a S) →
      ¬ (finrank F (labelSpan (F := F) d.b (Finset.univ \ S)) = 7 ∧
        finrank F (labelSpan (F := F) d.c (Finset.univ \ S)) = 8)

/-- Exchanging the second and output modes excludes the ranks `(8,7)` as well. -/
theorem zorn_no_mixed_singular_six_circuit_swap (hM : ZornNoMixedSingularSixCircuit F)
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (S : Finset (Fin 18))
    (hS : ZornSixLabelCircuit d.a S) (hWN : TotallySingular (labelKernel d.a S)) :
    ¬ (finrank F (labelSpan (F := F) d.b (Finset.univ \ S)) = 8 ∧
        finrank F (labelSpan (F := F) d.c (Finset.univ \ S)) = 7) := by
  rintro ⟨hb,hc⟩
  let s := d.toZornTrilinear.swapSecondThird.toCoordinate
  let e := LinearEquiv.ofInvolutive (zornConjugateLinear (F := F)) zornConjugate_involutive
  have hT := singular_six_circuit_transport d.a s.a e (zorn_swap_second_third_eval_a d)
    (fun x => zornNorm_conjugate x) S ⟨hS,hWN⟩
  apply hM s S hT.1 hT.2
  let p := LinearEquiv.ofInvolutive (polarDualCoordinatesLinear (F := F)) polarDualCoordinates_involutive
  constructor
  · change finrank F (labelSpan (F := F) (fun i => p (d.c i)) _) = 7
    exact (finrank_labelSpan_unchanged_of_injective d.c _ p.toLinearMap p.injective).trans hc
  · change finrank F (labelSpan (F := F) (fun i => p (d.b i)) _) = 8
    exact (finrank_labelSpan_unchanged_of_injective d.b _ p.toLinearMap p.injective).trans hb

/-- A rank-seven second family on the local labels has a nonzero null kernel vector supported
on four or six circuit labels. -/
theorem zorn_singular_six_circuit_second_missing_input
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (S : Finset (Fin 18))
    (hS : ZornSixLabelCircuit d.a S)
    (hFiveA : ∀ S : Finset (Fin 18), S.card = 5 → finrank F (labelSpan (F := F) d.a S) = 5)
    (hFiveC : ∀ S : Finset (Fin 18), S.card = 5 → finrank F (labelSpan (F := F) d.c S) = 5)
    (hb : finrank F (labelSpan (F := F) d.b (Finset.univ \ S)) = 7) :
    ∃ y ∈ labelKernel d.b (Finset.univ \ S), y ≠ 0 ∧ zornNorm y = 0 ∧
      activeVectorLabels d.b y ⊆ S ∧
      ((activeVectorLabels d.b y).card = 4 ∨ (activeVectorLabels d.b y).card = 6) := by
  have hW := zorn_six_circuit_labelKernel_finrank d.a S hS
  obtain ⟨x,hx⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := F) (M := labelKernel d.a S)).mp (by omega)
  have hxN : x.1 ≠ 0 := fun h => hx (Subtype.ext h)
  have hDim := labelKernel_finrank d.b (Finset.univ \ S)
  obtain ⟨y,hy⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := F)
    (M := labelKernel d.b (Finset.univ \ S))).mp (by omega)
  have hyN : y.1 ≠ 0 := fun h => hy (Subtype.ext h)
  have hActSub : activeLabels d x.1 ⊆ Finset.univ \ S := fun i hi =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun h =>
      (mem_activeLabels _ _ _).mp hi ((mem_labelKernel _ _ _).mp x.2 i h)⟩
  have hy0 := active_second_kernel_totallySingular d hxN y.1 ((mem_labelKernel _ _ _).mpr (fun i hi =>
    (mem_labelKernel _ _ _).mp y.2 i (hActSub hi)))
  have hSup : activeVectorLabels d.b y.1 ⊆ S := by
    intro i hi
    by_contra h
    exact (mem_activeVectorLabels _ _ _).mp hi ((mem_labelKernel _ _ _).mp y.2 i
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h⟩))
  let e := d.toZornTrilinear.swapFirstSecond.toCoordinate
  have h4 := zorn_nonzero_first_active_card_lower e (zornConjugate_ne_zero hyN)
  rw [zorn_swapFirstSecond_active] at h4
  have h5 := zorn_second_null_five_active_impossible_of_five_wise d hFiveA hFiveC y.1 hyN hy0
  have h6 := Finset.card_le_card hSup
  rw [hS.1] at h6
  exact ⟨y.1,y.2,hyN,hy0,hSup,by omega⟩

/-- A rank-seven output family on the local labels has a nonzero null kernel vector supported
on four or six circuit labels. -/
theorem zorn_singular_six_circuit_output_missing_input
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (S : Finset (Fin 18))
    (hS : ZornSixLabelCircuit d.a S)
    (hFiveA : ∀ S : Finset (Fin 18), S.card = 5 → finrank F (labelSpan (F := F) d.a S) = 5)
    (hFiveB : ∀ S : Finset (Fin 18), S.card = 5 → finrank F (labelSpan (F := F) d.b S) = 5)
    (hFiveC : ∀ S : Finset (Fin 18), S.card = 5 → finrank F (labelSpan (F := F) d.c S) = 5)
    (hc : finrank F (labelSpan (F := F) d.c (Finset.univ \ S)) = 7) :
    ∃ z ∈ labelKernel d.c (Finset.univ \ S), z ≠ 0 ∧ zornNorm z = 0 ∧
      activeVectorLabels d.c z ⊆ S ∧
      ((activeVectorLabels d.c z).card = 4 ∨ (activeVectorLabels d.c z).card = 6) := by
  have hW := zorn_six_circuit_labelKernel_finrank d.a S hS
  obtain ⟨x,hx⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := F) (M := labelKernel d.a S)).mp (by omega)
  have hxN : x.1 ≠ 0 := fun h => hx (Subtype.ext h)
  have hDim := labelKernel_finrank d.c (Finset.univ \ S)
  obtain ⟨z,hz⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := F)
    (M := labelKernel d.c (Finset.univ \ S))).mp (by omega)
  have hzN : z.1 ≠ 0 := fun h => hz (Subtype.ext h)
  have hActSub : activeLabels d x.1 ⊆ Finset.univ \ S := fun i hi =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun h =>
      (mem_activeLabels _ _ _).mp hi ((mem_labelKernel _ _ _).mp x.2 i h)⟩
  have hz0 := active_output_kernel_totallySingular d hxN z.1 ((mem_labelKernel _ _ _).mpr (fun i hi =>
    (mem_labelKernel _ _ _).mp z.2 i (hActSub hi)))
  have hSup : activeVectorLabels d.c z.1 ⊆ S := by
    intro i hi
    by_contra h
    exact (mem_activeVectorLabels _ _ _).mp hi ((mem_labelKernel _ _ _).mp z.2 i
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h⟩))
  let D := d.toZornTrilinear.swapSecondThird.toCoordinate
  let t := polarDualCoordinates z.1
  have ht : t ≠ 0 := fun he => hzN ((Function.LeftInverse.injective polarDualCoordinates_involutive)
    (he.trans (polarDualCoordinatesLinear (F := F)).map_zero.symm))
  have ht0 : zornNorm t = 0 := (zornNorm_polarDualCoordinates z.1).trans hz0
  have hEq : activeVectorLabels D.b t = activeVectorLabels d.c z.1 := (zorn_output_coordinate_supports d 0 z.1).2
  obtain ⟨hDA,_,hDC⟩ := zorn_coordinate_output_swap_preserves_five_wise d hFiveA hFiveB hFiveC
  have h5 := zorn_second_null_five_active_impossible_of_five_wise D hDA hDC t ht ht0
  have h4 := zorn_nonzero_first_active_card_lower D.toZornTrilinear.swapFirstSecond.toCoordinate
    (zornConjugate_ne_zero ht)
  rw [zorn_swapFirstSecond_active,hEq] at h4
  rw [hEq] at h5
  have h6 := Finset.card_le_card hSup
  rw [hS.1] at h6
  exact ⟨z.1,z.2,hzN,hz0,hSup,by omega⟩

/-- If the full contraction of a second input and an output covector vanishes, a support of at
most four labels for either of them forces their supports to be disjoint, by five-wise
independence of the first coefficients. -/
theorem zorn_zero_contraction_short_supports_disjoint
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (hFiveA : ∀ S : Finset (Fin 18), S.card = 5 → finrank F (labelSpan (F := F) d.a S) = 5)
    (y z : Vec 8 F)
    (hContr : ∀ x : Vec 8 F, ∑ t, dot (d.a t) x * dot (d.b t) y * dot (d.c t) z = 0)
    (hShort : (activeVectorLabels d.b y).card ≤ 4 ∨ (activeVectorLabels d.c z).card ≤ 4) :
    Disjoint (activeVectorLabels d.b y) (activeVectorLabels d.c z) := by
  classical
  have hBig (J : Finset (Fin 18)) (hJ : J.card ≤ 4) (hJsub : ∀ t, t ∉ J →
      dot (d.b t) y * dot (d.c t) z = 0) :
      ∀ t, dot (d.b t) y * dot (d.c t) z = 0 := by
    obtain ⟨R,hJR,hR⟩ := Finset.exists_superset_card_eq (show J.card ≤ 5 by omega)
      (by simp)
    have hLI : LinearIndependent F (fun i : R => d.a i.1) := by
      rw [linearIndependent_labelSpan_card,hR,hFiveA R hR]
    let μ (t : Fin 18) := dot (d.b t) y * dot (d.c t) z
    have hOut (t : Fin 18) (ht : t ∉ R) : μ t = 0 := hJsub t (fun h => ht (hJR h))
    have hVec : ∑ i : R, μ i.1 • d.a i.1 = 0 := by
      funext j
      have h := hContr (Pi.single j 1)
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
      rw [Finset.sum_coe_sort R (fun i => μ i * d.a i j)]
      rw [Finset.sum_subset (f := fun i => μ i * d.a i j) (Finset.subset_univ R)
        (fun t _ ht => by rw [hOut t ht,zero_mul])]
      rw [← h]
      apply Finset.sum_congr rfl
      intro t _
      simp only [μ,dot,Pi.single_apply,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,
        ite_true]
      ring
    have hz := (Fintype.linearIndependent_iff.mp hLI) (fun i => μ i.1) hVec
    intro t
    by_cases ht : t ∈ R
    · exact hz ⟨t,ht⟩
    · exact hOut t ht
  rw [Finset.disjoint_left]
  intro t hy hz
  rcases hShort with h | h
  · have := hBig _ h (fun s hs => by
      rw [mem_activeVectorLabels,not_not] at hs
      rw [hs,zero_mul]) t
    exact (mul_ne_zero ((mem_activeVectorLabels _ _ _).mp hy) ((mem_activeVectorLabels _ _ _).mp hz)) this
  · have := hBig _ h (fun s hs => by
      rw [mem_activeVectorLabels,not_not] at hs
      rw [hs,mul_zero]) t
    exact (mul_ne_zero ((mem_activeVectorLabels _ _ _).mp hy) ((mem_activeVectorLabels _ _ _).mp hz)) this

end OctonionRank
