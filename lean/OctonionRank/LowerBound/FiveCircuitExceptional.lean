import OctonionRank.LowerBound.FiveCircuitFrame

/-! Exceptional labels of a five-label dependence with totally singular polar radical `R`.
Some local label vanishes on `R`; each such label vanishes on one of the two totally singular
three-spaces `T_u = R ⊕ ⟨u⟩`, `T_v = R ⊕ ⟨v⟩`; each of these carries at most one label; and an
exceptional label has an opposing input supported on it alone among the local labels in
exactly one of the two opposing modes. -/

namespace OctonionRank

open Module

set_option linter.unusedSectionVars false

variable {F : Type*} [Field F] [CharP F 2] [IsAlgClosed F]

omit [CharP F 2] [IsAlgClosed F] in
theorem fiveCircuit_dot_smul_right {n : ℕ} (a x : Vec n F) (c : F) :
    dot a (c • x) = c * dot a x := by
  change dotLinear a (c • x) = _
  rw [map_smul, smul_eq_mul]
  rfl

namespace FiveFrame

variable {d : Decomposition (zornTensor : Tensor 8 8 8 F) 18} {E : Finset (Fin 18)}
  {u v : Vec 8 F}

/-- Linear forms on `W` vanishing on the radical are determined by their values on `u,v`. -/
theorem form_eq (fr : FiveFrame d E u v) (t : Fin 18)
    (ht : ∀ r ∈ pairOrthogonal (labelKernel d.a E) u v, dot (d.a t) r = 0)
    {w : Vec 8 F} (hw : w ∈ labelKernel d.a E) :
    dot (d.a t) w = zornPolar v w * dot (d.a t) u + zornPolar u w * dot (d.a t) v := by
  obtain ⟨hr, he⟩ := fr.decomp hw
  conv_lhs => rw [he]
  change dotLinear (d.a t) _ = _
  rw [map_add, map_add, map_smul, map_smul]
  change dot (d.a t) _ + _ * dot (d.a t) u + _ * dot (d.a t) v = _
  rw [ht _ hr, zero_add]

/-- **Step A.** With totally singular radical, some local label vanishes on the radical. -/
theorem exists_radical_label [DecidableEq F] (fr : FiveFrame d E u v)
    (hSing : ∀ r ∈ pairOrthogonal (labelKernel d.a E) u v, zornNorm r = 0) :
    ∃ t ∉ E, ∀ r ∈ pairOrthogonal (labelKernel d.a E) u v, dot (d.a t) r = 0 := by
  by_contra! hAll
  set R := pairOrthogonal (labelKernel d.a E) u v
  obtain ⟨x, hxR, hxA⟩ := exists_pencil_input_realizing_support d.a R fr.rad2
  have hAct : ∀ t ∉ E, dot (d.a t) x ≠ 0 := by
    intro t ht
    have hmem : t ∈ subspaceSupport d.a R := by
      obtain ⟨r, hr, hne⟩ := hAll t ht
      exact (mem_subspaceSupport _ _ _).mpr ⟨r, hr, hne⟩
    rw [← hxA] at hmem
    exact (mem_activeVectorLabels _ _ _).mp hmem
  obtain ⟨t₀, ht₀⟩ : (Finset.univ \ E).Nonempty := by
    rw [← Finset.card_pos, fr.local_card]; decide
  have hx : x ≠ 0 := by
    intro h
    apply hAct t₀ (Finset.mem_sdiff.mp ht₀).2
    rw [h]; simp [dot]
  have hCount := zorn_radical_label_count d (Finset.univ \ E) (labelKernel d.a E) fr.outside x
    (fr.radical_le hxR) hx (hSing x hxR) (fun w hw => fr.rad x hxR w hw) u v fr.hu fr.hv
    (by rw [fr.huv]; exact one_ne_zero)
    (fun i hi => absurd hi (hAct i.1 (Finset.mem_sdiff.mp i.2).2))
    (local_all_active_surjective d _ x fr.local_maps.2
      (fun i => hAct i.1 (Finset.mem_sdiff.mp i.2).2))
  have hEmpty : (Finset.univ.filter
      (fun i : (Finset.univ \ E : Finset (Fin 18)) => dot (d.a i.1) x = 0)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _
    exact hAct i.1 (Finset.mem_sdiff.mp i.2).2
  rw [hEmpty, fr.local_card] at hCount
  omega

/-- **Step B.** A label vanishing on the radical vanishes at `u` or at `v`. -/
theorem radical_label_half (fr : FiveFrame d E u v) (t : Fin 18) (htE : t ∉ E)
    (ht : ∀ r ∈ pairOrthogonal (labelKernel d.a E) u v, dot (d.a t) r = 0) :
    dot (d.a t) u = 0 ∨ dot (d.a t) v = 0 := by
  by_contra! h
  obtain ⟨hau, hav⟩ := h
  set H := labelKernel d.a (insert t E)
  have hRankE : finrank F (labelSpan (F := F) d.a E) = 4 := by
    have := labelKernel_finrank d.a E
    rw [fr.dim] at this
    omega
  have hH3 : 3 ≤ finrank F H := by
    have h1 := labelKernel_finrank d.a (insert t E)
    have h2 := four_circuit_finrank_labelSpan_union_le d.a E {t}
    rw [Finset.card_singleton, hRankE] at h2
    have hins : insert t E = E ∪ {t} := by
      ext i; simp [or_comm]
    rw [← hins] at h2
    change finrank F H + _ = 8 at h1
    omega
  have hHW : ∀ w ∈ H, w ∈ labelKernel d.a E ∧ dot (d.a t) w = 0 := by
    intro w hw
    rw [mem_labelKernel] at hw
    exact ⟨(mem_labelKernel _ _ _).mpr fun i hi => hw i (Finset.mem_insert_of_mem hi),
      hw t (Finset.mem_insert_self _ _)⟩
  have hTwo : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have hPolar : ∀ w ∈ H, ∀ w' ∈ H, zornPolar w w' = 0 := by
    intro w hw w' hw'
    obtain ⟨hwW, hwt⟩ := hHW w hw
    obtain ⟨hwW', hwt'⟩ := hHW w' hw'
    rw [fr.polar_eq hwW hwW']
    rw [fr.form_eq t ht hwW] at hwt
    rw [fr.form_eq t ht hwW'] at hwt'
    have key : dot (d.a t) u * (zornPolar v w * zornPolar u w' + zornPolar u w * zornPolar v w') = 0 := by
      linear_combination zornPolar u w' * hwt + zornPolar u w * hwt' -
        zornPolar u w * zornPolar u w' * dot (d.a t) v * hTwo
    exact (mul_eq_zero.mp key).resolve_left hau
  set h₀ := dot (d.a t) v • u + (-dot (d.a t) u) • v
  have hh₀W : h₀ ∈ labelKernel d.a E :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ fr.hu) (Submodule.smul_mem _ _ fr.hv)
  have hh₀ : h₀ ∈ H := by
    rw [mem_labelKernel]
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · change dotLinear (d.a i) h₀ = 0
      rw [map_add, map_smul, map_smul]
      change _ * dot (d.a i) u + _ * dot (d.a i) v = 0
      ring
    · exact (mem_labelKernel _ _ _).mp hh₀W i hi
  have hN : zornNorm h₀ ≠ 0 := by
    rw [zornNorm_add, zornNorm_smul, zornNorm_smul, fr.hu0, fr.hv0, zornPolar_smul_left,
      zornPolar_smul_right, fr.huv]
    simpa using mul_ne_zero hav hau
  have hLow := four_circuit_polar_zero_nonnull_support_lower d H (by omega) hPolar h₀ hh₀ hN
  have hSub := subspaceSupport_labelKernel_subset d.a (insert t E)
  change subspaceSupport d.a H ⊆ _ at hSub
  have hCard : (Finset.univ \ insert t E).card = 12 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_insert_of_notMem htE, fr.card]
  have := Finset.card_le_card hSub
  omega

/-- The half `T_u = R ⊕ ⟨u⟩` of `W`. -/
theorem half_dim (fr : FiveFrame d E u v) :
    finrank F (polarOrthogonalIn (labelKernel d.a E) u) = 3 := by
  have := polarOrthogonalIn_finrank (labelKernel d.a E) fr.hv fr.huv
  rw [fr.dim] at this
  omega

theorem half_singular (fr : FiveFrame d E u v)
    (hSing : ∀ r ∈ pairOrthogonal (labelKernel d.a E) u v, zornNorm r = 0) :
    TotallySingular (polarOrthogonalIn (labelKernel d.a E) u) := by
  intro w hw
  have h2 : zornPolar u w = 0 := hw.2
  rw [fr.norm_eq hSing hw.1, h2, mul_zero]

/-- A label vanishing on the radical and at `u` vanishes on `T_u`. -/
theorem vanish_half (fr : FiveFrame d E u v) (t : Fin 18)
    (ht : ∀ r ∈ pairOrthogonal (labelKernel d.a E) u v, dot (d.a t) r = 0)
    (htu : dot (d.a t) u = 0) :
    ∀ w ∈ polarOrthogonalIn (labelKernel d.a E) u, dot (d.a t) w = 0 := by
  intro w hw
  have h2 : zornPolar u w = 0 := hw.2
  rw [fr.form_eq t ht hw.1, htu, h2]
  ring

/-- A label vanishing on `T_u` vanishes on the radical and at `u`, but not at `v`. -/
theorem half_label_facts (fr : FiveFrame d E u v) (t : Fin 18) (htE : t ∉ E)
    (ht : ∀ w ∈ polarOrthogonalIn (labelKernel d.a E) u, dot (d.a t) w = 0) :
    (∀ r ∈ pairOrthogonal (labelKernel d.a E) u v, dot (d.a t) r = 0) ∧
      dot (d.a t) u = 0 ∧ dot (d.a t) v ≠ 0 := by
  have hR : ∀ r ∈ pairOrthogonal (labelKernel d.a E) u v, dot (d.a t) r = 0 :=
    fun r hr => ht r ⟨hr.1, hr.2.1⟩
  have hU : dot (d.a t) u = 0 := ht u ⟨fr.hu, zornPolar_self_eq_zero u⟩
  refine ⟨hR, hU, fun hV => ?_⟩
  have hmem : t ∈ subspaceSupport d.a (labelKernel d.a E) := by
    rw [fr.supp]; simpa using htE
  obtain ⟨w, hw, hne⟩ := (mem_subspaceSupport _ _ _).mp hmem
  apply hne
  rw [fr.form_eq t hR hw, hU, hV]
  ring

/-- **Step C.** At most one local label vanishes on `T_u`. -/
theorem half_unique (h12 : ZornSingularThreeUsesTwelve F) (fr : FiveFrame d E u v)
    (hSing : ∀ r ∈ pairOrthogonal (labelKernel d.a E) u v, zornNorm r = 0)
    (t t' : Fin 18) (htE : t ∉ E) (htE' : t' ∉ E)
    (ht : ∀ w ∈ polarOrthogonalIn (labelKernel d.a E) u, dot (d.a t) w = 0)
    (ht' : ∀ w ∈ polarOrthogonalIn (labelKernel d.a E) u, dot (d.a t') w = 0) : t = t' := by
  classical
  by_contra hne
  set T := polarOrthogonalIn (labelKernel d.a E) u
  have hLow := h12 d T fr.half_dim (fr.half_singular hSing)
  have hSub : subspaceSupport d.a T ⊆ (Finset.univ \ E) \ {t, t'} := by
    intro i hi
    obtain ⟨w, hw, hne'⟩ := (mem_subspaceSupport _ _ _).mp hi
    have hiW : i ∈ subspaceSupport d.a (labelKernel d.a E) :=
      (mem_subspaceSupport _ _ _).mpr ⟨w, hw.1, hne'⟩
    rw [fr.supp] at hiW
    refine Finset.mem_sdiff.mpr ⟨hiW, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl)
    · exact hne' (ht w hw)
    · exact hne' (ht' w hw)
  have hCard : ((Finset.univ \ E) \ {t, t'}).card = 11 := by
    rw [Finset.card_sdiff_of_subset, fr.local_card, Finset.card_pair hne]
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> simpa
  have := Finset.card_le_card hSub
  omega

/-- The labels active on `T_u` when `e` vanishes there. -/
theorem half_support (h12 : ZornSingularThreeUsesTwelve F) (fr : FiveFrame d E u v)
    (hSing : ∀ r ∈ pairOrthogonal (labelKernel d.a E) u v, zornNorm r = 0)
    (e : Fin 18) (heE : e ∉ E)
    (he : ∀ w ∈ polarOrthogonalIn (labelKernel d.a E) u, dot (d.a e) w = 0) :
    subspaceSupport d.a (polarOrthogonalIn (labelKernel d.a E) u) = (Finset.univ \ E).erase e := by
  set T := polarOrthogonalIn (labelKernel d.a E) u
  have hSub : subspaceSupport d.a T ⊆ (Finset.univ \ E).erase e := by
    intro i hi
    obtain ⟨w, hw, hne'⟩ := (mem_subspaceSupport _ _ _).mp hi
    have hiW : i ∈ subspaceSupport d.a (labelKernel d.a E) :=
      (mem_subspaceSupport _ _ _).mpr ⟨w, hw.1, hne'⟩
    rw [fr.supp] at hiW
    refine Finset.mem_erase.mpr ⟨?_, hiW⟩
    rintro rfl
    exact hne' (he w hw)
  apply Finset.eq_of_subset_of_card_le hSub
  rw [Finset.card_erase_of_mem (by simpa using heE), fr.local_card]
  exact h12 d T fr.half_dim (fr.half_singular hSing)

/-- **Step D.** An exceptional label has an opposing input supported on it alone. -/
theorem half_sparse (h12 : ZornSingularThreeUsesTwelve F) (fr : FiveFrame d E u v)
    (hSing : ∀ r ∈ pairOrthogonal (labelKernel d.a E) u v, zornNorm r = 0)
    (e : Fin 18) (heE : e ∉ E)
    (he : ∀ w ∈ polarOrthogonalIn (labelKernel d.a E) u, dot (d.a e) w = 0) :
    (∃ y, (∀ t ∉ E, t ≠ e → dot (d.b t) y = 0) ∧ dot (d.b e) y = 1) ∨
      (∃ z, (∀ t ∉ E, t ≠ e → dot (d.c t) z = 0) ∧ dot (d.c e) z = 1) := by
  set T := polarOrthogonalIn (labelKernel d.a E) u
  have hSupp := fr.half_support h12 hSing e heE he
  have hCard : (subspaceSupport d.a T).card = 12 := by
    rw [hSupp, Finset.card_erase_of_mem (by simpa using heE), fr.local_card]
  have hCon := zorn_twelve_label_singular_three_one_opposing_rank_at_most_seven d T fr.half_dim
    (fr.half_singular hSing) hCard
  dsimp only at hCon
  rw [hSupp] at hCon
  have hMem : ∀ t ∉ E, t ≠ e → t ∈ (Finset.univ \ E).erase e := fun t ht hte =>
    Finset.mem_erase.mpr ⟨hte, by simpa using ht⟩
  rcases hCon with hB | hC
  · left
    have hDim := labelKernel_finrank d.b ((Finset.univ \ E).erase e)
    obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (show labelKernel d.b ((Finset.univ \ E).erase e) ≠ ⊥ by
        intro h; rw [h, finrank_bot] at hDim; omega)
    have hye : dot (d.b e) y ≠ 0 := by
      intro h0
      apply hy0
      have : y ∈ labelKernel d.b (Finset.univ \ E) := by
        rw [mem_labelKernel]
        intro t ht
        by_cases hte : t = e
        · rw [hte]; exact h0
        · exact (mem_labelKernel _ _ _).mp hy t (Finset.mem_erase.mpr ⟨hte, ht⟩)
      rw [fr.input_kernel_bot] at this
      exact this
    refine ⟨(dot (d.b e) y)⁻¹ • y, fun t ht hte => ?_, ?_⟩
    · rw [fiveCircuit_dot_smul_right, (mem_labelKernel _ _ _).mp hy t (hMem t ht hte), mul_zero]
    · rw [fiveCircuit_dot_smul_right, inv_mul_cancel₀ hye]
  · right
    have hDim := labelKernel_finrank d.c ((Finset.univ \ E).erase e)
    obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (show labelKernel d.c ((Finset.univ \ E).erase e) ≠ ⊥ by
        intro h; rw [h, finrank_bot] at hDim; omega)
    have hze : dot (d.c e) z ≠ 0 := by
      intro h0
      apply hz0
      have : z ∈ labelKernel d.c (Finset.univ \ E) := by
        rw [mem_labelKernel]
        intro t ht
        by_cases hte : t = e
        · rw [hte]; exact h0
        · exact (mem_labelKernel _ _ _).mp hz t (Finset.mem_erase.mpr ⟨hte, ht⟩)
      rw [fr.output_kernel_bot] at this
      exact this
    refine ⟨(dot (d.c e) z)⁻¹ • z, fun t ht hte => ?_, ?_⟩
    · rw [fiveCircuit_dot_smul_right, (mem_labelKernel _ _ _).mp hz t (hMem t ht hte), mul_zero]
    · rw [fiveCircuit_dot_smul_right, inv_mul_cancel₀ hze]

/-- **Step E.** An exceptional label cannot have sparse inputs in both opposing modes. -/
theorem half_not_both (fr : FiveFrame d E u v)
    (hSing : ∀ r ∈ pairOrthogonal (labelKernel d.a E) u v, zornNorm r = 0)
    (e : Fin 18) (heE : e ∉ E)
    (he : ∀ w ∈ polarOrthogonalIn (labelKernel d.a E) u, dot (d.a e) w = 0)
    (y z : Vec 8 F) (hy : ∀ t ∉ E, t ≠ e → dot (d.b t) y = 0) (hye : dot (d.b e) y = 1)
    (hz : ∀ t ∉ E, t ≠ e → dot (d.c t) z = 0) (hze : dot (d.c e) z = 1) : False := by
  set R := pairOrthogonal (labelKernel d.a E) u v
  set K := (Finset.univ \ E).erase e
  obtain ⟨r, hr, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show R ≠ ⊥ by
      intro h; have := fr.rad2; change finrank F R = 2 at this; rw [h, finrank_bot] at this
      omega)
  have hrW := fr.radical_le hr
  have hActive : ∀ x ∈ polarOrthogonalIn (labelKernel d.a E) u, activeLabels d x ⊆ K := by
    intro x hx t ht
    have ht' := (mem_activeLabels _ _ _).mp ht
    refine Finset.mem_erase.mpr ⟨?_, ?_⟩
    · rintro rfl; exact ht' (he x hx)
    · have : t ∉ E := fun htE => ht' ((mem_labelKernel _ _ _).mp hx.1 t htE)
      simpa using this
  have hSep : ∀ s : F, u ≠ s • r := by
    intro s hs
    have := fr.vu
    rw [hs, zornPolar_smul_right, zornPolar_symm, fr.rad r hr v fr.hv, mul_zero] at this
    exact zero_ne_one this
  have hyK : y ∈ labelKernel d.b K := (mem_labelKernel _ _ _).mpr fun t ht =>
    hy t (by simpa using (Finset.mem_erase.mp ht).2) (Finset.mem_erase.mp ht).1
  have hzK : z ∈ labelKernel d.c K := (mem_labelKernel _ _ _).mpr fun t ht =>
    hz t (by simpa using (Finset.mem_erase.mp ht).2) (Finset.mem_erase.mp ht).1
  have hC := zorn_pencil_opposing_kernels_contract_zero d r u hr0 hSep (hSing r hr) fr.hu0
    (fr.rad r hr u fr.hu) K (hActive r ⟨hrW, hr.2.1⟩)
    (hActive u ⟨fr.hu, zornPolar_self_eq_zero u⟩) v y z hyK hzK
  obtain ⟨_, _, hev⟩ := fr.half_label_facts e heE he
  rw [zorn_local_term_sum d (Finset.univ \ E) v y (fun i hi => fr.outside i hi v fr.hv),
    fiveCircuit_dot_sum_left, Finset.sum_eq_single e] at hC
  · rw [hye, hze, mul_one, mul_one] at hC
    exact hev hC
  · intro t ht hte
    rw [hy t (by simpa using ht) hte, mul_zero, zero_mul]
  · intro h; exact absurd (by simpa using heE) h

end FiveFrame

end OctonionRank
