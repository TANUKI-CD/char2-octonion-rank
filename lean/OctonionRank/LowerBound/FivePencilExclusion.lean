import OctonionRank.LowerBound.FivePencilProducts
import OctonionRank.LowerBound.SingularSixCircuitSetup

/-! The null-pencil residual of the five-circuit exclusion.

Let `P` be a totally singular pencil inside the annihilator `W` of a dependent five-label set,
with support `S`. The second (and output) coefficients on `S` span at least seven dimensions.
Otherwise the four-dimensional space `W y₁ + W y₂`, for `y₁, y₂` spanning the kernel of the
second coefficients on `S`, lies both in the output span of `S` and in the output span of the
`13 - |S|` labels outside `E ∪ S`, which is too much for the full output span of the thirteen
local labels. Sylvester's inequality at a point of `P` then gives `|S| ≥ 10`. -/

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

/-- Expansion of a Zorn product through a decomposition. -/
theorem fivePencil_zorn_expand (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (x y : Vec 8 F) : zorn x y = ∑ t, (dot (d.a t) x * dot (d.b t) y) • d.c t := by
  rw [← eval_zornTensor, d.eval_eq]
  funext o
  simp [Finset.sum_apply]

theorem fivePencil_finrank_labelSpan_le_card (v : Fin 18 → Vec 8 F) (S : Finset (Fin 18)) :
    finrank F (labelSpan (F := F) v S) ≤ S.card := by
  classical
  have h := finrank_span_finset_le_card (R := F) (S.image v)
  rw [Finset.coe_image] at h
  exact h.trans Finset.card_image_le

/-- Labels outside the support vanish on the pencil. -/
theorem fivePencil_dot_eq_zero_of_not_mem (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    {P : Submodule F (Vec 8 F)} {x : Vec 8 F} (hx : x ∈ P) {t : Fin 18}
    (ht : t ∉ subspaceSupport d.a P) : dot (d.a t) x = 0 := by
  by_contra h
  exact ht ((mem_subspaceSupport _ _ _).mpr ⟨x, hx, h⟩)

/-- The pencil kills the second kernel of its support on the left. -/
theorem fivePencil_left_kill (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    {P : Submodule F (Vec 8 F)} {x y : Vec 8 F} (hx : x ∈ P)
    (hy : y ∈ labelKernel d.b (subspaceSupport d.a P)) : zorn x y = 0 := by
  rw [fivePencil_zorn_expand d]
  apply Finset.sum_eq_zero
  intro t _
  by_cases ht : t ∈ subspaceSupport d.a P
  · rw [(mem_labelKernel _ _ _).mp hy t ht, mul_zero, zero_smul]
  · rw [fivePencil_dot_eq_zero_of_not_mem d hx ht, zero_mul, zero_smul]

variable [IsAlgClosed F]

/-- For a totally singular pencil with support `S`: the second span on `S` has rank at least
six, and every product with the second kernel of `S` lies in the output span of `S`. -/
theorem fivePencil_second_kernel_products (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (P : Submodule F (Vec 8 F)) (hP2 : finrank F P = 2) (hPS : TotallySingular P) :
    6 ≤ finrank F (labelSpan (F := F) d.b (subspaceSupport d.a P)) ∧
      ∀ x y, y ∈ labelKernel d.b (subspaceSupport d.a P) →
        zorn x y ∈ labelSpan (F := F) d.c (subspaceSupport d.a P) := by
  set S := subspaceSupport d.a P
  obtain ⟨p, hp, q, hq, hind⟩ := fivePencil_exists_independent_pair hP2
  have hp0 : p ≠ 0 := by
    intro h
    have := (hind 1 0 (by rw [h, smul_zero, zero_smul, add_zero])).1
    exact one_ne_zero this
  have hqp (s : F) : q ≠ s • p := by
    intro h
    have := (hind (-s) 1 (by rw [h, one_smul, neg_smul, neg_add_cancel])).2
    exact one_ne_zero this
  obtain ⟨hK2, _, hProd⟩ := zorn_null_pencil_geometry hp0 hqp (hPS p hp) (hPS q hq)
    (zornPolar_eq_zero_of_totallySingular hPS hp hq)
  have hKle : labelKernel d.b S ≤ zornCommonRightKernel p q := fun y hy =>
    ⟨fivePencil_left_kill d hp hy, fivePencil_left_kill d hq hy⟩
  refine ⟨?_, fun x y hy => ?_⟩
  · have h1 := Submodule.finrank_mono hKle
    have h2 := labelKernel_finrank d.b S
    omega
  · have hmem : zorn x y ∈ zornPencilImage p q := by
      rw [← hProd]
      exact Submodule.subset_span ⟨x, y, hKle hy, rfl⟩
    have hRange (w : Vec 8 F) (hw : w ∈ P) :
        (zornLeft w).range ≤ labelSpan (F := F) d.c S := by
      have h := zorn_first_output_range_le d w
      rw [outputColumns_range_eq_labelSpan] at h
      refine h.trans (labelSpan_mono d.c fun t ht => ?_)
      exact (mem_subspaceSupport _ _ _).mpr ⟨w, hw, (mem_activeLabels _ _ _).mp ht⟩
    exact sup_le (hRange p hp) (hRange q hq) hmem

/-- Sylvester's inequality at a point realizing the support of a totally singular pencil. -/
theorem fivePencil_sylvester (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (P : Submodule F (Vec 8 F)) (hP2 : finrank F P = 2) (hPS : TotallySingular P) :
    finrank F (labelSpan (F := F) d.b (subspaceSupport d.a P)) +
      finrank F (labelSpan (F := F) d.c (subspaceSupport d.a P)) ≤
        4 + (subspaceSupport d.a P).card := by
  obtain ⟨x, hx, hU⟩ := exists_pencil_input_realizing_support d.a P hP2
  change activeLabels d x = subspaceSupport d.a P at hU
  have h8 := zorn_two_subspace_support_lower d P hP2.ge
  have hx0 : x ≠ 0 := by
    intro hz
    have h0 : activeLabels d (0 : Vec 8 F) = ∅ := by
      ext i
      simp [mem_activeLabels, dot]
    rw [hz, h0] at hU
    rw [← hU, Finset.card_empty] at h8
    omega
  have hR := firstSlice_active_rank_lower d x
  rw [firstSlice_zorn_rank_at_null hx0 (hPS x hx), outputColumns_rank, inputRows_rank, hU] at hR
  omega

variable [CharP F 2]

/-- **Rank six is impossible.** For a totally singular pencil inside the annihilator of a
dependent five-label set, the second coefficients on its support do not span exactly six
dimensions. -/
theorem fivePencil_second_rank_ne_six (h13 : ZornNoThirteenLabelSingularFour F)
    (h12 : ZornSingularThreeUsesTwelve F) (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (E : Finset (Fin 18)) (P : Submodule F (Vec 8 F)) (hE : E.card = 5)
    (hDep : finrank F (labelSpan (F := F) d.a E) ≠ 5) (hP2 : finrank F P = 2)
    (hPS : TotallySingular P) (hPW : P ≤ labelKernel d.a E) :
    finrank F (labelSpan (F := F) d.b (subspaceSupport d.a P)) ≠ 6 := by
  classical
  intro hb
  obtain ⟨u, v, fr⟩ := five_frame_exists h13 d E hE hDep
  by_cases hSing : ∀ r ∈ pairOrthogonal (labelKernel d.a E) u v, zornNorm r = 0
  · exact five_frame_singular_radical_impossible h12 fr hSing
  push Not at hSing
  obtain ⟨r, hr, hrN⟩ := hSing
  set S := subspaceSupport d.a P
  set W := labelKernel d.a E
  set J := (Finset.univ \ E) \ S
  have hY : finrank F (labelKernel d.b S) = 2 := by
    have h := labelKernel_finrank d.b S
    omega
  obtain ⟨y₁, hy₁, y₂, hy₂, hind⟩ := fivePencil_exists_independent_pair hY
  have hy : ∀ p ∈ P, zorn p y₁ = 0 ∧ zorn p y₂ = 0 := fun p hp =>
    ⟨fivePencil_left_kill d hp hy₁, fivePencil_left_kill d hp hy₂⟩
  have hQ := fr.pencil_products_finrank hr hrN hP2 hPS hPW hy hind
  obtain ⟨_, hProd⟩ := fivePencil_second_kernel_products d P hP2 hPS
  have hSE : S ⊆ Finset.univ \ E := by
    intro t ht
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun htE => ?_⟩
    obtain ⟨x, hx, hne⟩ := (mem_subspaceSupport _ _ _).mp ht
    exact hne ((mem_labelKernel _ _ _).mp (hPW hx) t htE)
  have hJcard : J.card + S.card = 13 := by
    have h1 := Finset.card_sdiff_of_subset hSE
    have h2 := Finset.card_le_card hSE
    rw [fr.local_card] at h1 h2
    change J.card = 13 - S.card at h1
    omega
  -- Products of `W` with the second kernel of `S` use only the labels of `J`.
  have hWJ (x y : Vec 8 F) (hx : x ∈ W) (hyS : y ∈ labelKernel d.b S) :
      zorn x y ∈ labelSpan (F := F) d.c J := by
    rw [fivePencil_zorn_expand d]
    apply Submodule.sum_mem
    intro t _
    by_cases htE : t ∈ E
    · rw [(mem_labelKernel _ _ _).mp hx t htE, zero_mul, zero_smul]
      exact Submodule.zero_mem _
    by_cases htS : t ∈ S
    · rw [(mem_labelKernel _ _ _).mp hyS t htS, mul_zero, zero_smul]
      exact Submodule.zero_mem _
    · apply Submodule.smul_mem
      exact Submodule.subset_span ⟨t, Finset.mem_sdiff.mpr
        ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, htE⟩, htS⟩, rfl⟩
  set Q := W.map (zornRight y₁) ⊔ W.map (zornRight y₂)
  have hQle (V : Submodule F (Vec 8 F))
      (hV : ∀ x y, x ∈ W → y ∈ labelKernel d.b S → zorn x y ∈ V) : Q ≤ V := by
    apply sup_le
    · rintro _ ⟨x, hx, rfl⟩
      exact hV x y₁ hx hy₁
    · rintro _ ⟨x, hx, rfl⟩
      exact hV x y₂ hx hy₂
  have hQS : Q ≤ labelSpan (F := F) d.c S := hQle _ fun x y _ hyS => hProd x y hyS
  have hQJ : Q ≤ labelSpan (F := F) d.c J := hQle _ fun x y hx hyS => hWJ x y hx hyS
  have hInf := Submodule.finrank_mono (le_inf hQS hQJ)
  -- The output span of the thirteen local labels is everything.
  have hFull : finrank F (labelSpan (F := F) d.c (Finset.univ \ E)) = 8 := by
    have h := labelKernel_finrank d.c (Finset.univ \ E)
    rw [fr.output_kernel_bot, finrank_bot] at h
    omega
  have hSup : labelSpan (F := F) d.c (Finset.univ \ E) ≤
      labelSpan (F := F) d.c S ⊔ labelSpan (F := F) d.c J := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t, ht, rfl⟩
    by_cases htS : t ∈ S
    · exact (le_sup_left : labelSpan (F := F) d.c S ≤ _) (Submodule.subset_span ⟨t, htS, rfl⟩)
    · exact (le_sup_right : labelSpan (F := F) d.c J ≤ _)
        (Submodule.subset_span ⟨t, Finset.mem_sdiff.mpr ⟨ht, htS⟩, rfl⟩)
  have hSupDim := Submodule.finrank_mono hSup
  have hSI := Submodule.finrank_sup_add_finrank_inf_eq (labelSpan (F := F) d.c S)
    (labelSpan (F := F) d.c J)
  have hJ := fivePencil_finrank_labelSpan_le_card d.c J
  have hSyl : finrank F (labelSpan (F := F) d.b S) + finrank F (labelSpan (F := F) d.c S) ≤
      4 + S.card := fivePencil_sylvester d P hP2 hPS
  have hb' : finrank F (labelSpan (F := F) d.b S) = 6 := hb
  have hQ' : finrank F Q = 4 := hQ
  omega

/-- The second coefficients on the support of such a pencil span at least seven dimensions. -/
theorem fivePencil_second_rank_ge_seven (h13 : ZornNoThirteenLabelSingularFour F)
    (h12 : ZornSingularThreeUsesTwelve F) (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (E : Finset (Fin 18)) (P : Submodule F (Vec 8 F)) (hE : E.card = 5)
    (hDep : finrank F (labelSpan (F := F) d.a E) ≠ 5) (hP2 : finrank F P = 2)
    (hPS : TotallySingular P) (hPW : P ≤ labelKernel d.a E) :
    7 ≤ finrank F (labelSpan (F := F) d.b (subspaceSupport d.a P)) := by
  have h6 := (fivePencil_second_kernel_products d P hP2 hPS).1
  have hne := fivePencil_second_rank_ne_six h13 h12 d E P hE hDep hP2 hPS hPW
  omega

/-- The output coefficients on the support of such a pencil span at least seven dimensions,
by exchanging the second and output modes. -/
theorem fivePencil_output_rank_ge_seven (h13 : ZornNoThirteenLabelSingularFour F)
    (h12 : ZornSingularThreeUsesTwelve F) (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (E : Finset (Fin 18)) (P : Submodule F (Vec 8 F)) (hE : E.card = 5)
    (hDep : finrank F (labelSpan (F := F) d.a E) ≠ 5) (hP2 : finrank F P = 2)
    (hPS : TotallySingular P) (hPW : P ≤ labelKernel d.a E) :
    7 ≤ finrank F (labelSpan (F := F) d.c (subspaceSupport d.a P)) := by
  let D := d.toZornTrilinear.swapSecondThird.toCoordinate
  let e := LinearEquiv.ofInvolutive zornConjugateLinear (zornConjugate_involutive (K := F))
  have hEval := zorn_swap_second_third_eval_a d
  change ∀ x i, dot (d.a i) x = 0 ↔ dot (D.a i) (e x) = 0 at hEval
  let P' := P.map e.toLinearMap
  have hKer := labelKernel_map_of_eval_zero_iff d.a D.a e hEval E
  have hDep' : finrank F (labelSpan (F := F) D.a E) ≠ 5 := by
    rw [finrank_labelSpan_of_eval_zero_iff d.a D.a e hEval E]
    exact hDep
  have hP2' : finrank F P' = 2 := by rw [LinearEquiv.finrank_map_eq, hP2]
  have hPS' : TotallySingular P' := by
    rintro _ ⟨x, hx, rfl⟩
    change zornNorm (zornConjugate x) = 0
    rw [zornNorm_conjugate]
    exact hPS x hx
  have hPW' : P' ≤ labelKernel D.a E := hKer ▸ Submodule.map_mono hPW
  have hSupp : subspaceSupport D.a P' = subspaceSupport d.a P := by
    ext t
    rw [mem_subspaceSupport, mem_subspaceSupport]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, hne⟩
      exact ⟨x, hx, fun h => hne ((hEval x t).mp h)⟩
    · rintro ⟨x, hx, hne⟩
      exact ⟨e x, ⟨x, hx, rfl⟩, fun h => hne ((hEval x t).mpr h)⟩
  let pe := LinearEquiv.ofInvolutive (polarDualCoordinatesLinear (F := F))
    polarDualCoordinates_involutive
  have hEvalC (x : Vec 8 F) (i : Fin 18) : dot (d.c i) x = 0 ↔ dot (D.b i) (pe x) = 0 := by
    change dot (d.c i) x = 0 ↔ dot (polarDualCoordinates (d.c i)) (polarDualCoordinates x) = 0
    rw [dot_polarDualCoordinates (polarDualCoordinates (d.c i)), polarDualCoordinates_involutive,
      zornPolar_polarDualCoordinates]
  have hRank := fivePencil_second_rank_ge_seven h13 h12 D E P' hE hDep' hP2' hPS' hPW'
  rw [hSupp, finrank_labelSpan_of_eval_zero_iff d.c D.b pe hEvalC] at hRank
  exact hRank

/-- **The null-pencil bound.** A totally singular pencil inside the annihilator
of a dependent five-label set is supported on at least ten labels. -/
theorem zorn_five_circuit_null_pencil (h13 : ZornNoThirteenLabelSingularFour F)
    (h12 : ZornSingularThreeUsesTwelve F) : ZornFiveCircuitNullPencil F := by
  intro d E P hE hDep hP2 hPS hPW
  have hb := fivePencil_second_rank_ge_seven h13 h12 d E P hE hDep hP2 hPS hPW
  have hc := fivePencil_output_rank_ge_seven h13 h12 d E P hE hDep hP2 hPS hPW
  have hs := fivePencil_sylvester d P hP2 hPS
  omega

/-- **No five-label circuit**, given the thirteen-label and twelve-label bounds. -/
theorem zorn_no_five_circuit_of_singular_bounds (h13 : ZornNoThirteenLabelSingularFour F)
    (h12 : ZornSingularThreeUsesTwelve F) : ZornNoFiveCircuit F :=
  zorn_no_five_circuit_of_null_pencil h13 h12 (zorn_five_circuit_null_pencil h13 h12)

end OctonionRank
