import OctonionRank.LowerBound.FiveCircuitExceptional

/-! The exceptional labels of a five-circuit frame with a totally
singular radical: both halves `T_u, T_v` carry exactly one exceptional label, their sparse
opposing inputs lie in opposite modes, and these inputs have zero full contraction. -/

namespace OctonionRank

open Module

set_option linter.unusedSectionVars false

variable {F : Type*} [Field F] [CharP F 2] [IsAlgClosed F]

omit [CharP F 2] [IsAlgClosed F] in
theorem pairOrthogonal_comm (W : Submodule F (Vec 8 F)) (u v : Vec 8 F) :
    pairOrthogonal W v u = pairOrthogonal W u v := by
  ext x; simp only [mem_pairOrthogonal]; tauto

omit [CharP F 2] [IsAlgClosed F] in
/-- Two opposing inputs of one mode supported on two different labels outside a five-label set
span a pencil supported on at most seven labels. -/
theorem two_sparse_same_mode_impossible (w : Fin 18 → Vec 8 F)
    (hPencil : ∀ Y : Submodule F (Vec 8 F), 2 ≤ finrank F Y → 8 ≤ (subspaceSupport w Y).card)
    (E : Finset (Fin 18)) (hE : E.card = 5) (e₁ e₂ : Fin 18) (he₁ : e₁ ∉ E) (he₂ : e₂ ∉ E)
    (hne : e₁ ≠ e₂)
    (y₁ y₂ : Vec 8 F) (h₁ : ∀ t ∉ E, t ≠ e₁ → dot (w t) y₁ = 0) (h₁e : dot (w e₁) y₁ = 1)
    (h₂ : ∀ t ∉ E, t ≠ e₂ → dot (w t) y₂ = 0) (h₂e : dot (w e₂) y₂ = 1) : False := by
  classical
  have h12 : dot (w e₁) y₂ = 0 := h₂ e₁ he₁ hne
  have h21 : dot (w e₂) y₁ = 0 := h₁ e₂ he₂ (Ne.symm hne)
  have hInd : LinearIndependent F ![y₁, y₂] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have e1 := congrArg (dotLinear (w e₁)) hst
    have e2 := congrArg (dotLinear (w e₂)) hst
    rw [map_add, map_smul, map_smul, map_zero] at e1 e2
    change s * dot (w e₁) y₁ + t * dot (w e₁) y₂ = 0 at e1
    change s * dot (w e₂) y₁ + t * dot (w e₂) y₂ = 0 at e2
    rw [h₁e, h12] at e1
    rw [h21, h₂e] at e2
    constructor
    · simpa using e1
    · simpa using e2
  set Y := Submodule.span F (Set.range ![y₁, y₂])
  have hY : finrank F Y = 2 := by
    rw [finrank_span_eq_card hInd, Fintype.card_fin]
  have hSub : subspaceSupport w Y ⊆ E ∪ {e₁, e₂} := by
    intro t ht
    obtain ⟨y, hy, hne'⟩ := (mem_subspaceSupport _ _ _).mp ht
    by_contra hout
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hout
    obtain ⟨htE, hte₁, hte₂⟩ := hout
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hy
    apply hne'
    rw [Fin.sum_univ_two]
    change dotLinear (w t) _ = 0
    rw [map_add, map_smul, map_smul]
    change c 0 * dot (w t) y₁ + c 1 * dot (w t) y₂ = 0
    rw [h₁ t htE hte₁, h₂ t htE hte₂]
    ring
  have hLow := hPencil Y hY.ge
  have hCard : (E ∪ {e₁, e₂}).card ≤ 7 := by
    have := Finset.card_union_le E {e₁, e₂}
    have := Finset.card_le_two (a := e₁) (b := e₂)
    omega
  have := Finset.card_le_card hSub
  omega

namespace FiveFrame

variable {d : Decomposition (zornTensor : Tensor 8 8 8 F) 18} {E : Finset (Fin 18)}
  {u v : Vec 8 F}

/-- A nonzero output covector killing the local output columns except `e` gives a sparse
output input for `e`. -/
theorem output_kernel_bot_of_not_sparse (fr : FiveFrame d E u v) (e : Fin 18) (heE : e ∉ E)
    (hNot : ¬ ∃ z, (∀ t ∉ E, t ≠ e → dot (d.c t) z = 0) ∧ dot (d.c e) z = 1) :
    labelKernel d.c ((Finset.univ \ E).erase e) = ⊥ := by
  rw [eq_bot_iff]
  intro z hz
  rw [Submodule.mem_bot]
  by_contra hz0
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
  apply hNot
  refine ⟨(dot (d.c e) z)⁻¹ • z, fun t ht hte => ?_, ?_⟩
  · rw [fiveCircuit_dot_smul_right, (mem_labelKernel _ _ _).mp hz t
      (Finset.mem_erase.mpr ⟨hte, by simpa using ht⟩), mul_zero]
  · rw [fiveCircuit_dot_smul_right, inv_mul_cancel₀ hze]

theorem input_kernel_bot_of_not_sparse (fr : FiveFrame d E u v) (e : Fin 18) (heE : e ∉ E)
    (hNot : ¬ ∃ y, (∀ t ∉ E, t ≠ e → dot (d.b t) y = 0) ∧ dot (d.b e) y = 1) :
    labelKernel d.b ((Finset.univ \ E).erase e) = ⊥ := by
  rw [eq_bot_iff]
  intro z hz
  rw [Submodule.mem_bot]
  by_contra hz0
  have hze : dot (d.b e) z ≠ 0 := by
    intro h0
    apply hz0
    have : z ∈ labelKernel d.b (Finset.univ \ E) := by
      rw [mem_labelKernel]
      intro t ht
      by_cases hte : t = e
      · rw [hte]; exact h0
      · exact (mem_labelKernel _ _ _).mp hz t (Finset.mem_erase.mpr ⟨hte, ht⟩)
    rw [fr.input_kernel_bot] at this
    exact this
  apply hNot
  refine ⟨(dot (d.b e) z)⁻¹ • z, fun t ht hte => ?_, ?_⟩
  · rw [fiveCircuit_dot_smul_right, (mem_labelKernel _ _ _).mp hz t
      (Finset.mem_erase.mpr ⟨hte, by simpa using ht⟩), mul_zero]
  · rw [fiveCircuit_dot_smul_right, inv_mul_cancel₀ hze]

/-- **Step F.** If `T_u` carries an exceptional label, so does `T_v`. -/
theorem half_exists_of_other [DecidableEq F] (h12 : ZornSingularThreeUsesTwelve F)
    (fr : FiveFrame d E u v)
    (hSing : ∀ r ∈ pairOrthogonal (labelKernel d.a E) u v, zornNorm r = 0)
    (e : Fin 18) (heE : e ∉ E)
    (he : ∀ w ∈ polarOrthogonalIn (labelKernel d.a E) u, dot (d.a e) w = 0) :
    ∃ e' ∉ E, ∀ w ∈ polarOrthogonalIn (labelKernel d.a E) v, dot (d.a e') w = 0 := by
  by_contra! hNone
  set R := pairOrthogonal (labelKernel d.a E) u v
  set L := Finset.univ \ E
  have hSingS : ∀ r ∈ pairOrthogonal (labelKernel d.a E) v u, zornNorm r = 0 := by
    rw [pairOrthogonal_comm]; exact hSing
  -- the only local label vanishing on `R` is `e`
  have hOnly : ∀ t ∉ E, (∀ r ∈ R, dot (d.a t) r = 0) → t = e := by
    intro t htE ht
    rcases fr.radical_label_half t htE ht with htu | htv
    · exact fr.half_unique h12 hSing t e htE heE (fr.vanish_half t ht htu) he
    · exfalso
      obtain ⟨w, hw, hne⟩ := hNone t htE
      exact hne (fr.swap.vanish_half t (by rw [pairOrthogonal_comm]; exact ht) htv w hw)
  obtain ⟨heR, _, hev⟩ := fr.half_label_facts e heE he
  obtain ⟨x, hxR, hxA⟩ := exists_pencil_input_realizing_support d.a R fr.rad2
  have hAct : ∀ t ∉ E, dot (d.a t) x = 0 ↔ t = e := by
    intro t htE
    constructor
    · intro h0
      apply hOnly t htE
      intro r hr
      by_contra hne
      have hmem : t ∈ subspaceSupport d.a R := (mem_subspaceSupport _ _ _).mpr ⟨r, hr, hne⟩
      rw [← hxA] at hmem
      exact (mem_activeVectorLabels _ _ _).mp hmem h0
    · rintro rfl; exact heR x hxR
  obtain ⟨t₀, ht₀L, ht₀e⟩ : ∃ t₀ ∈ L, t₀ ≠ e := by
    obtain ⟨t₀, ht₀⟩ := Finset.exists_mem_ne (by rw [fr.local_card]; decide :
      1 < (Finset.univ \ E).card) e
    exact ⟨t₀, ht₀.1, ht₀.2⟩
  have hx : x ≠ 0 := by
    intro h
    have := (hAct t₀ (Finset.mem_sdiff.mp ht₀L).2).not.mpr ht₀e
    rw [h] at this
    simp [dot] at this
  have heL : e ∈ L := by simpa [L] using heE
  have hFilter : (Finset.univ.filter (fun i : L => dot (d.a i.1) x = 0)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro i hi j hj
    have hi' := (hAct i.1 (Finset.mem_sdiff.mp i.2).2).mp (Finset.mem_filter.mp hi).2
    have hj' := (hAct j.1 (Finset.mem_sdiff.mp j.2).2).mp (Finset.mem_filter.mp hj).2
    exact Subtype.ext (hi'.trans hj'.symm)
  have hActSet : L.filter (fun t => dot (d.a t) x ≠ 0) = L.erase e := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨htL, ht⟩
      exact ⟨fun h => ht ((hAct t (Finset.mem_sdiff.mp htL).2).mpr h), htL⟩
    · rintro ⟨hte, htL⟩
      exact ⟨htL, fun h => hte ((hAct t (Finset.mem_sdiff.mp htL).2).mp h)⟩
  have hxW := fr.radical_le hxR
  rcases fr.half_sparse h12 hSing e heE he with ⟨y, hy, hye⟩ | ⟨z, hz, hze⟩
  · have hNotC : ¬ ∃ z, (∀ t ∉ E, t ≠ e → dot (d.c t) z = 0) ∧ dot (d.c e) z = 1 := by
      rintro ⟨z, hz, hze⟩
      exact fr.half_not_both hSing e heE he y z hy hye hz hze
    have hCount := zorn_radical_label_count d L (labelKernel d.a E) fr.outside x hxW hx
      (hSing x hxR) (fun w hw => fr.rad x hxR w hw) u v fr.hu fr.hv
      (by rw [fr.huv]; exact one_ne_zero) (fun i hi => by
        have hie := (hAct i.1 (Finset.mem_sdiff.mp i.2).2).mp hi
        refine ⟨⟨y, conicTermInput_single_of_sparse d L i y (fun t ht hti => ?_) ?_⟩,
          v, fr.hv, ?_⟩
        · exact hy t (Finset.mem_sdiff.mp ht).2 (hie ▸ hti)
        · rw [hie]; exact hye
        · rw [hie]; exact hev)
      (local_active_columns_surjective d L x (by
        rw [hActSet]; exact fr.output_kernel_bot_of_not_sparse e heE hNotC))
    rw [fr.local_card] at hCount
    omega
  · have hNotB : ¬ ∃ y, (∀ t ∉ E, t ≠ e → dot (d.b t) y = 0) ∧ dot (d.b e) y = 1 := by
      rintro ⟨y, hy, hye⟩
      exact fr.half_not_both hSing e heE he y z hy hye hz hze
    have hCount := zorn_radical_label_count_C d L (labelKernel d.a E) fr.outside x hxW hx
      (hSing x hxR) (fun w hw => fr.rad x hxR w hw) u v fr.hu fr.hv
      (by rw [fr.huv]; exact one_ne_zero) (fun i hi => by
        have hie := (hAct i.1 (Finset.mem_sdiff.mp i.2).2).mp hi
        refine ⟨conicTermOutput_ker_coord_of_sparse d L i z (fun t ht hti => ?_) ?_,
          v, fr.hv, ?_⟩
        · exact hz t (Finset.mem_sdiff.mp ht).2 (hie ▸ hti)
        · rw [hie]; exact hze
        · rw [hie]; exact hev)
      (local_active_inputs_injective d L x (by
        rw [hActSet]; exact fr.input_kernel_bot_of_not_sparse e heE hNotB))
    rw [fr.local_card] at hCount
    omega

/-- Two independent vectors of the radical. -/
theorem radical_pair (fr : FiveFrame d E u v) :
    ∃ r₁ ∈ pairOrthogonal (labelKernel d.a E) u v, ∃ r₂ ∈ pairOrthogonal (labelKernel d.a E) u v,
      r₁ ≠ 0 ∧ ∀ s : F, r₂ ≠ s • r₁ := by
  set R := pairOrthogonal (labelKernel d.a E) u v
  have h2 : finrank F R = 2 := fr.rad2
  obtain ⟨r₁, hr₁, hr₁0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show R ≠ ⊥ by intro h; rw [h, finrank_bot] at h2; omega)
  refine ⟨r₁, hr₁, ?_⟩
  by_contra! hAll
  have hle : R ≤ Submodule.span F {r₁} := by
    intro r hr
    obtain ⟨s, hs⟩ := hAll r hr hr₁0
    rw [hs]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have := Submodule.finrank_mono hle
  rw [finrank_span_singleton hr₁0] at this
  omega

/-- **Step H.** Sparse opposing inputs for two labels vanishing on the radical have zero full
contraction. -/
theorem sparse_contraction (fr : FiveFrame d E u v)
    (hSing : ∀ r ∈ pairOrthogonal (labelKernel d.a E) u v, zornNorm r = 0)
    (e₁ e₂ : Fin 18)
    (h₁ : ∀ r ∈ pairOrthogonal (labelKernel d.a E) u v, dot (d.a e₁) r = 0)
    (h₂ : ∀ r ∈ pairOrthogonal (labelKernel d.a E) u v, dot (d.a e₂) r = 0)
    (y z : Vec 8 F) (hy : ∀ t ∉ E, t ≠ e₁ → dot (d.b t) y = 0)
    (hz : ∀ t ∉ E, t ≠ e₂ → dot (d.c t) z = 0) :
    ∀ x, dot (zorn x y) z = 0 := by
  classical
  obtain ⟨r₁, hr₁, r₂, hr₂, hr₁0, hSep⟩ := fr.radical_pair
  set K := (Finset.univ \ E) \ {e₁, e₂}
  have hAct : ∀ r ∈ pairOrthogonal (labelKernel d.a E) u v, activeLabels d r ⊆ K := by
    intro r hr t ht
    have ht' := (mem_activeLabels _ _ _).mp ht
    simp only [K, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, not_or]
    refine ⟨fun htE => ht' ((mem_labelKernel _ _ _).mp (fr.radical_le hr) t htE), ?_, ?_⟩
    · rintro rfl; exact ht' (h₁ r hr)
    · rintro rfl; exact ht' (h₂ r hr)
  have hyK : y ∈ labelKernel d.b K := (mem_labelKernel _ _ _).mpr fun t ht => by
    simp only [K, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, not_or] at ht
    exact hy t ht.1 ht.2.1
  have hzK : z ∈ labelKernel d.c K := (mem_labelKernel _ _ _).mpr fun t ht => by
    simp only [K, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, not_or] at ht
    exact hz t ht.1 ht.2.2
  intro x
  exact zorn_pencil_opposing_kernels_contract_zero d r₁ r₂ hr₁0 hSep (hSing r₁ hr₁)
    (hSing r₂ hr₂) (fr.rad r₁ hr₁ r₂ (fr.radical_le hr₂)) K (hAct r₁ hr₁) (hAct r₂ hr₂) x y z
    hyK hzK

/-- **Exceptional labels with totally singular radical.** Exactly two local labels vanish on
the radical, one on each half; their sparse opposing inputs `y` (second mode, for `e₁`) and `z`
(output mode, for `e₂`) exist and have zero full contraction. -/
theorem cor_five_singular [DecidableEq F] (h12 : ZornSingularThreeUsesTwelve F)
    (fr : FiveFrame d E u v)
    (hSing : ∀ r ∈ pairOrthogonal (labelKernel d.a E) u v, zornNorm r = 0) :
    ∃ e₁ e₂ : Fin 18, ∃ y z : Vec 8 F, e₁ ∉ E ∧ e₂ ∉ E ∧ e₁ ≠ e₂ ∧
      (∀ t ∉ E, (∀ r ∈ pairOrthogonal (labelKernel d.a E) u v, dot (d.a t) r = 0) →
        t = e₁ ∨ t = e₂) ∧
      ((∀ w ∈ polarOrthogonalIn (labelKernel d.a E) u, dot (d.a e₁) w = 0) ∧
          (∀ w ∈ polarOrthogonalIn (labelKernel d.a E) v, dot (d.a e₂) w = 0) ∨
        (∀ w ∈ polarOrthogonalIn (labelKernel d.a E) v, dot (d.a e₁) w = 0) ∧
          (∀ w ∈ polarOrthogonalIn (labelKernel d.a E) u, dot (d.a e₂) w = 0)) ∧
      (∀ t ∉ E, t ≠ e₁ → dot (d.b t) y = 0) ∧ dot (d.b e₁) y = 1 ∧
      (∀ t ∉ E, t ≠ e₂ → dot (d.c t) z = 0) ∧ dot (d.c e₂) z = 1 ∧
      ∀ x, dot (zorn x y) z = 0 := by
  have hSingS : ∀ r ∈ pairOrthogonal (labelKernel d.a E) v u, zornNorm r = 0 := by
    rw [pairOrthogonal_comm]; exact hSing
  -- one exceptional label on each half
  obtain ⟨eu, heuE, heu, ev, hevE, hev⟩ :
      ∃ eu ∉ E, (∀ w ∈ polarOrthogonalIn (labelKernel d.a E) u, dot (d.a eu) w = 0) ∧
        ∃ ev ∉ E, ∀ w ∈ polarOrthogonalIn (labelKernel d.a E) v, dot (d.a ev) w = 0 := by
    obtain ⟨t, htE, htR⟩ := fr.exists_radical_label hSing
    rcases fr.radical_label_half t htE htR with htu | htv
    · have h1 := fr.vanish_half t htR htu
      obtain ⟨e', he'E, he'⟩ := fr.half_exists_of_other h12 hSing t htE h1
      exact ⟨t, htE, h1, e', he'E, he'⟩
    · have h1 := fr.swap.vanish_half t (by rw [pairOrthogonal_comm]; exact htR) htv
      obtain ⟨e', he'E, he'⟩ := fr.swap.half_exists_of_other h12 hSingS t htE h1
      exact ⟨e', he'E, he', t, htE, h1⟩
  obtain ⟨heuR, _, heuv⟩ := fr.half_label_facts eu heuE heu
  obtain ⟨hevR', hevv, _⟩ := fr.swap.half_label_facts ev hevE hev
  have hevR : ∀ r ∈ pairOrthogonal (labelKernel d.a E) u v, dot (d.a ev) r = 0 := by
    rw [← pairOrthogonal_comm]; exact hevR'
  have hne : eu ≠ ev := by
    rintro rfl; exact heuv hevv
  have hOnly : ∀ t ∉ E, (∀ r ∈ pairOrthogonal (labelKernel d.a E) u v, dot (d.a t) r = 0) →
      t = eu ∨ t = ev := by
    intro t htE ht
    rcases fr.radical_label_half t htE ht with htu | htv
    · exact Or.inl (fr.half_unique h12 hSing t eu htE heuE (fr.vanish_half t ht htu) heu)
    · exact Or.inr (fr.swap.half_unique h12 hSingS t ev htE hevE
        (fr.swap.vanish_half t (by rw [pairOrthogonal_comm]; exact ht) htv) hev)
  rcases fr.half_sparse h12 hSing eu heuE heu with ⟨yu, hyu, hyue⟩ | ⟨zu, hzu, hzue⟩ <;>
  rcases fr.swap.half_sparse h12 hSingS ev hevE hev with ⟨yv, hyv, hyve⟩ | ⟨zv, hzv, hzve⟩
  · exact (two_sparse_same_mode_impossible d.b (zorn_second_two_subspace_support_lower d) E
      fr.card eu ev heuE hevE hne yu yv hyu hyue hyv hyve).elim
  · exact ⟨eu, ev, yu, zv, heuE, hevE, hne, hOnly, Or.inl ⟨heu, hev⟩, hyu, hyue, hzv, hzve,
      fr.sparse_contraction hSing eu ev heuR hevR yu zv hyu hzv⟩
  · exact ⟨ev, eu, yv, zu, hevE, heuE, hne.symm, fun t htE ht => (hOnly t htE ht).symm,
      Or.inr ⟨hev, heu⟩, hyv, hyve, hzu, hzue,
      fr.sparse_contraction hSing ev eu hevR heuR yv zu hyv hzu⟩
  · exact (two_sparse_same_mode_impossible d.c (zorn_third_two_subspace_support_lower d) E
      fr.card eu ev heuE hevE hne zu zv hzu hzue hzv hzve).elim

end FiveFrame

end OctonionRank
