import OctonionRank.LowerBound.FiveCircuitLambdaMain

/-! Groups of core labels by their roots on the radical, and the group bound.

For a nonzero `x ∈ R`, the core labels vanishing at `x` form a group. Two labels of a group cut
the same plane out of one of the halves `T_u, T_v`; all labels of a group of size at least two
cut the same plane out of the same half, which the corresponding exceptional label also kills.
The pencil bound and the exclusion of seven active labels give groups of size at most three, so
eleven core labels force a group of size at most two. -/

namespace OctonionRank

open Module

set_option linter.unusedSectionVars false

variable {F : Type*} [Field F]

omit [Field F] in
theorem submodule_le_or_le_of_union [Field F] {P A B : Submodule F (Vec 8 F)}
    (h : ∀ w ∈ P, w ∈ A ∨ w ∈ B) : P ≤ A ∨ P ≤ B := by
  by_contra! hc
  obtain ⟨⟨w₁, hw₁P, hw₁A⟩, ⟨w₂, hw₂P, hw₂B⟩⟩ := And.intro
    (Set.not_subset.mp hc.1) (Set.not_subset.mp hc.2)
  have hw₁B : w₁ ∈ B := (h w₁ hw₁P).resolve_left hw₁A
  have hw₂A : w₂ ∈ A := (h w₂ hw₂P).resolve_right hw₂B
  rcases h (w₁ + w₂) (P.add_mem hw₁P hw₂P) with hs | hs
  · apply hw₁A
    have := A.sub_mem hs hw₂A
    rwa [add_sub_cancel_right] at this
  · apply hw₂B
    have := B.sub_mem hs hw₁B
    rwa [add_sub_cancel_left] at this

/-- Cutting a subspace by a linear form nonzero on it lowers the dimension by one. -/
theorem finrank_inf_dot_ker (V : Submodule F (Vec 8 F)) (a : Vec 8 F)
    (h : ∃ r ∈ V, dot a r ≠ 0) :
    finrank F ↥(V ⊓ LinearMap.ker (dotLinear a)) + 1 = finrank F V := by
  obtain ⟨r, hr, hne⟩ := h
  let f := (dotLinear a).domRestrict V
  have hf : Function.Surjective f := fun c =>
    ⟨(c / dot a r) • ⟨r, hr⟩, by
      change dotLinear a ((c / dot a r) • r) = c
      rw [map_smul]; change c / dot a r * dot a r = c; field_simp⟩
  have h1 := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hf, finrank_top, Module.finrank_self] at h1
  have hk : LinearMap.ker f = (V ⊓ LinearMap.ker (dotLinear a)).comap V.subtype := by
    ext w; simp [f, LinearMap.mem_ker]
  rw [hk, (Submodule.comapSubtypeEquivOfLe inf_le_left).finrank_eq] at h1
  omega

/-- Two nonzero vectors of a line are proportional. -/
theorem proportional_of_finrank_one {K : Submodule F (Vec 8 F)} (hK : finrank F K = 1)
    {x x' : Vec 8 F} (hx : x ∈ K) (hx0 : x ≠ 0) (hx' : x' ∈ K) : ∃ c : F, x' = c • x := by
  have h := (finrank_eq_one_iff_of_nonzero' (⟨x, hx⟩ : K) (fun h => hx0 (congrArg Subtype.val h))).mp hK
  obtain ⟨c, hc⟩ := h ⟨x', hx'⟩
  exact ⟨c, (congrArg Subtype.val hc).symm⟩

variable [CharP F 2] [IsAlgClosed F]

namespace FiveSparse

variable {d : Decomposition (zornTensor : Tensor 8 8 8 F) 18} {E : Finset (Fin 18)}
  {u v : Vec 8 F} {e₁ e₂ : Fin 18} {y z : Vec 8 F}

theorem core_nonzero_on_radical (sp : FiveSparse d E u v e₁ e₂ y z) (t : Fin 18)
    (ht : t ∈ sp.core) : ∃ r ∈ pairOrthogonal (labelKernel d.a E) u v, dot (d.a t) r ≠ 0 := by
  obtain ⟨htE, ht1, ht2⟩ := (sp.mem_core t).mp ht
  by_contra! hall
  rcases sp.only t htE hall with h | h
  · exact ht1 h
  · exact ht2 h

theorem radical_le_half (sp : FiveSparse d E u v e₁ e₂ y z) :
    pairOrthogonal (labelKernel d.a E) u v ≤ polarOrthogonalIn (labelKernel d.a E) u :=
  fun _ hr => ⟨hr.1, hr.2.1⟩

theorem radical_le_half' (sp : FiveSparse d E u v e₁ e₂ y z) :
    pairOrthogonal (labelKernel d.a E) u v ≤ polarOrthogonalIn (labelKernel d.a E) v :=
  fun _ hr => ⟨hr.1, hr.2.2⟩

/-- The plane a core label cuts out of a half. -/
def plane (_ : FiveSparse d E u v e₁ e₂ y z) (h : Vec 8 F) (t : Fin 18) : Submodule F (Vec 8 F) :=
  polarOrthogonalIn (labelKernel d.a E) h ⊓ LinearMap.ker (dotLinear (d.a t))

theorem plane_finrank_u (sp : FiveSparse d E u v e₁ e₂ y z) (t : Fin 18) (ht : t ∈ sp.core) :
    finrank F (sp.plane u t) = 2 := by
  obtain ⟨r, hr, hne⟩ := sp.core_nonzero_on_radical t ht
  have := finrank_inf_dot_ker (polarOrthogonalIn (labelKernel d.a E) u) (d.a t)
    ⟨r, sp.radical_le_half hr, hne⟩
  rw [sp.fr.half_dim] at this
  change finrank F (sp.plane u t) + 1 = 3 at this
  omega

theorem plane_finrank_v (sp : FiveSparse d E u v e₁ e₂ y z) (t : Fin 18) (ht : t ∈ sp.core) :
    finrank F (sp.plane v t) = 2 := by
  obtain ⟨r, hr, hne⟩ := sp.core_nonzero_on_radical t ht
  have := finrank_inf_dot_ker (polarOrthogonalIn (labelKernel d.a E) v) (d.a t)
    ⟨r, sp.radical_le_half' hr, hne⟩
  rw [sp.fr.swap.half_dim] at this
  change finrank F (sp.plane v t) + 1 = 3 at this
  omega

/-- The hyperplane of a core label in `W`. -/
theorem hyper_finrank (sp : FiveSparse d E u v e₁ e₂ y z) (t : Fin 18) (ht : t ∈ sp.core) :
    finrank F ↥(labelKernel d.a E ⊓ LinearMap.ker (dotLinear (d.a t))) = 3 := by
  obtain ⟨r, hr, hne⟩ := sp.core_nonzero_on_radical t ht
  have := finrank_inf_dot_ker (labelKernel d.a E) (d.a t) ⟨r, sp.fr.radical_le hr, hne⟩
  rw [sp.fr.dim] at this
  omega

/-- A core label's hyperplane in `W` needs twelve labels, so no other core label vanishes on it. -/
theorem other_nonzero_on_hyper (h12 : ZornSingularThreeUsesTwelve F)
    (sp : FiveSparse d E u v e₁ e₂ y z) (s s' : Fin 18) (hs : s ∈ sp.core) (hs' : s' ∈ sp.core)
    (hne : s ≠ s') :
    ∃ w ∈ labelKernel d.a E ⊓ LinearMap.ker (dotLinear (d.a s)), dot (d.a s') w ≠ 0 := by
  classical
  by_contra! hall
  set H := labelKernel d.a E ⊓ LinearMap.ker (dotLinear (d.a s))
  have hLow := four_circuit_three_space_support_lower h12 d H (sp.hyper_finrank s hs).ge
  have hSub : subspaceSupport d.a H ⊆ (Finset.univ \ E) \ {s, s'} := by
    intro t ht
    obtain ⟨w, hw, hne'⟩ := (mem_subspaceSupport _ _ _).mp ht
    have htW : t ∈ subspaceSupport d.a (labelKernel d.a E) :=
      (mem_subspaceSupport _ _ _).mpr ⟨w, hw.1, hne'⟩
    rw [sp.fr.supp] at htW
    refine Finset.mem_sdiff.mpr ⟨htW, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl)
    · exact hne' hw.2
    · exact hne' (hall w hw)
  have hCard : ((Finset.univ \ E) \ {s, s'}).card = 11 := by
    rw [Finset.card_sdiff_of_subset, sp.fr.local_card, Finset.card_pair hne]
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact sp.core_sub hs
    · exact sp.core_sub hs'
  have := Finset.card_le_card hSub
  omega

/-- Two core labels of one group cut the same plane out of one half. -/
theorem pair_shares (h12 : ZornSingularThreeUsesTwelve F) (sp : FiveSparse d E u v e₁ e₂ y z)
    {x : Vec 8 F} (hxR : x ∈ pairOrthogonal (labelKernel d.a E) u v) (hx : x ≠ 0)
    (s s' : Fin 18) (hs : s ∈ sp.core) (hs' : s' ∈ sp.core) (hne : s ≠ s')
    (hsx : dot (d.a s) x = 0) (hs'x : dot (d.a s') x = 0) :
    sp.plane u s = sp.plane u s' ∨ sp.plane v s = sp.plane v s' := by
  classical
  set W := labelKernel d.a E
  set K := (W ⊓ LinearMap.ker (dotLinear (d.a s))) ⊓ LinearMap.ker (dotLinear (d.a s'))
  have hK2 : finrank F K = 2 := by
    have := finrank_inf_dot_ker _ (d.a s') (sp.other_nonzero_on_hyper h12 s s' hs hs' hne)
    rw [sp.hyper_finrank s hs] at this
    change finrank F K + 1 = 3 at this
    omega
  have hxW := sp.fr.radical_le hxR
  have hxK : x ∈ K := ⟨⟨hxW, hsx⟩, hs'x⟩
  have hKW : ∀ w ∈ K, w ∈ W := fun w hw => hw.1.1
  -- polar zero on `K`
  have hPolar : ∀ w₁ ∈ K, ∀ w₂ ∈ K, zornPolar w₁ w₂ = 0 := by
    intro w₁ hw₁ w₂ hw₂
    by_cases hc : ∃ c : F, w₁ = c • x
    · obtain ⟨c, rfl⟩ := hc
      rw [zornPolar_smul_left, sp.fr.rad x hxR w₂ (hKW w₂ hw₂), mul_zero]
    · push Not at hc
      have hInd : LinearIndependent F ![x, w₁] := by
        rw [LinearIndependent.pair_iff]
        intro a b hab
        by_cases hb : b = 0
        · subst hb
          rw [zero_smul, add_zero] at hab
          exact ⟨(smul_eq_zero.mp hab).resolve_right hx, rfl⟩
        · exfalso
          apply hc (-(a / b))
          have : b • w₁ = -(a • x) := eq_neg_of_add_eq_zero_right hab
          calc w₁ = b⁻¹ • (b • w₁) := by rw [smul_smul, inv_mul_cancel₀ hb, one_smul]
            _ = -(a / b) • x := by rw [this, smul_neg, smul_smul, neg_smul, div_eq_inv_mul]
      have hSpan : Submodule.span F (Set.range ![x, w₁]) = K := by
        apply Submodule.eq_of_le_of_finrank_eq
        · rw [Submodule.span_le]
          rintro _ ⟨i, rfl⟩
          fin_cases i
          · exact hxK
          · exact hw₁
        · rw [finrank_span_eq_card hInd, Fintype.card_fin, hK2]
      have hw₂' : w₂ ∈ Submodule.span F (Set.range ![x, w₁]) := by rw [hSpan]; exact hw₂
      rw [Submodule.mem_span_range_iff_exists_fun] at hw₂'
      obtain ⟨c, hc⟩ := hw₂'
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hc
      rw [← hc, zornPolar_add_right, zornPolar_smul_right, zornPolar_smul_right,
        zornPolar_self_eq_zero, zornPolar_symm, sp.fr.rad x hxR w₁ (hKW w₁ hw₁)]
      ring
  -- totally singular by the tangent bound
  have hSing : ∀ w ∈ K, zornNorm w = 0 := by
    by_contra! hn
    obtain ⟨w, hw, hwn⟩ := hn
    have hLow := four_circuit_polar_zero_nonnull_support_lower d K (by omega) hPolar w hw hwn
    have hSub : subspaceSupport d.a K ⊆ (Finset.univ \ E) \ {s, s'} := by
      intro t ht
      obtain ⟨w', hw', hne'⟩ := (mem_subspaceSupport _ _ _).mp ht
      have htW : t ∈ subspaceSupport d.a W :=
        (mem_subspaceSupport _ _ _).mpr ⟨w', hKW w' hw', hne'⟩
      rw [sp.fr.supp] at htW
      refine Finset.mem_sdiff.mpr ⟨htW, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl | rfl)
      · exact hne' hw'.1.2
      · exact hne' hw'.2
    have hCard : ((Finset.univ \ E) \ {s, s'}).card = 11 := by
      rw [Finset.card_sdiff_of_subset, sp.fr.local_card, Finset.card_pair hne]
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact sp.core_sub hs
      · exact sp.core_sub hs'
    have := Finset.card_le_card hSub
    omega
  have hHalf : K ≤ polarOrthogonalIn W u ∨ K ≤ polarOrthogonalIn W v := by
    apply submodule_le_or_le_of_union
    intro w hw
    have hN := sp.fr.norm_eq sp.sing (hKW w hw)
    rw [hSing w hw] at hN
    rcases mul_eq_zero.mp hN.symm with h | h
    · exact Or.inr ⟨hKW w hw, h⟩
    · exact Or.inl ⟨hKW w hw, h⟩
  rcases hHalf with hU | hV
  · left
    have e1 : K = sp.plane u s := Submodule.eq_of_le_of_finrank_eq
      (fun w hw => ⟨hU hw, hw.1.2⟩) (by rw [hK2, sp.plane_finrank_u s hs])
    have e2 : K = sp.plane u s' := Submodule.eq_of_le_of_finrank_eq
      (fun w hw => ⟨hU hw, hw.2⟩) (by rw [hK2, sp.plane_finrank_u s' hs'])
    rw [← e1, ← e2]
  · right
    have e1 : K = sp.plane v s := Submodule.eq_of_le_of_finrank_eq
      (fun w hw => ⟨hV hw, hw.1.2⟩) (by rw [hK2, sp.plane_finrank_v s hs])
    have e2 : K = sp.plane v s' := Submodule.eq_of_le_of_finrank_eq
      (fun w hw => ⟨hV hw, hw.2⟩) (by rw [hK2, sp.plane_finrank_v s' hs'])
    rw [← e1, ← e2]

/-- Two distinct core labels cannot cut the same planes out of both halves. -/
theorem not_both_planes (h12 : ZornSingularThreeUsesTwelve F) (sp : FiveSparse d E u v e₁ e₂ y z)
    (s s' : Fin 18) (hs : s ∈ sp.core) (hs' : s' ∈ sp.core) (hne : s ≠ s')
    (hu' : sp.plane u s = sp.plane u s') (hv' : sp.plane v s = sp.plane v s') : False := by
  set W := labelKernel d.a E
  set H := W ⊓ LinearMap.ker (dotLinear (d.a s))
  set R := pairOrthogonal W u v
  have hInf : sp.plane u s ⊓ sp.plane v s ≤ R ⊓ LinearMap.ker (dotLinear (d.a s)) := by
    intro w hw
    exact ⟨⟨hw.1.1.1, hw.1.1.2, hw.2.1.2⟩, hw.1.2⟩
  have hR1 : finrank F ↥(R ⊓ LinearMap.ker (dotLinear (d.a s))) = 1 := by
    have := finrank_inf_dot_ker R (d.a s) (sp.core_nonzero_on_radical s hs)
    rw [sp.fr.rad2] at this
    omega
  have hSupH : sp.plane u s ⊔ sp.plane v s ≤ H := sup_le (fun w hw => ⟨hw.1.1, hw.2⟩)
    (fun w hw => ⟨hw.1.1, hw.2⟩)
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq (sp.plane u s) (sp.plane v s)
  rw [sp.plane_finrank_u s hs, sp.plane_finrank_v s hs] at hdim
  have h1 := Submodule.finrank_mono hInf
  rw [hR1] at h1
  have hEq : sp.plane u s ⊔ sp.plane v s = H := Submodule.eq_of_le_of_finrank_eq hSupH (by
    have := Submodule.finrank_mono hSupH
    rw [sp.hyper_finrank s hs] at this ⊢
    omega)
  obtain ⟨w, hw0, hne'⟩ := sp.other_nonzero_on_hyper h12 s s' hs hs' hne
  have hw : w ∈ H := hw0
  rw [← hEq] at hw
  obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := Submodule.mem_sup.mp hw
  rw [hu'] at hw₁
  rw [hv'] at hw₂
  apply hne'
  change dotLinear (d.a s') (w₁ + w₂) = 0
  rw [map_add, hw₁.2, hw₂.2, add_zero]

/-- The exceptional label vanishing on a half. -/
theorem exceptional_on_half (sp : FiveSparse d E u v e₁ e₂ y z) (h : Vec 8 F) (hh : h = u ∨ h = v) :
    ∃ e, (e = e₁ ∨ e = e₂) ∧ ∀ w ∈ polarOrthogonalIn (labelKernel d.a E) h, dot (d.a e) w = 0 := by
  rcases sp.halves with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hh with rfl | rfl
  · exact ⟨e₁, Or.inl rfl, h1⟩
  · exact ⟨e₂, Or.inr rfl, h2⟩
  · exact ⟨e₂, Or.inr rfl, h2⟩
  · exact ⟨e₁, Or.inl rfl, h1⟩

/-- The active labels at a radical input are the core labels not vanishing there. -/
theorem active_at_radical [DecidableEq F] (sp : FiveSparse d E u v e₁ e₂ y z) {x : Vec 8 F}
    (hxR : x ∈ pairOrthogonal (labelKernel d.a E) u v) :
    activeLabels d x = sp.core.filter (fun s => dot (d.a s) x ≠ 0) := by
  ext t
  rw [mem_activeLabels, Finset.mem_filter, sp.mem_core]
  constructor
  · intro ht
    refine ⟨⟨fun htE => ht ((mem_labelKernel _ _ _).mp (sp.fr.radical_le hxR) t htE), ?_, ?_⟩, ht⟩
    · rintro rfl; exact ht (sp.lam_x_facts hxR).1
    · rintro rfl; exact ht (sp.lam_x_facts hxR).2
  · exact fun h => h.2

/-- **Group bound.** At most three core labels vanish at a nonzero radical input. -/
theorem group_le_three [DecidableEq F] (h12 : ZornSingularThreeUsesTwelve F) (sp : FiveSparse d E u v e₁ e₂ y z)
    {x : Vec 8 F} (hxR : x ∈ pairOrthogonal (labelKernel d.a E) u v) (hx : x ≠ 0) :
    (sp.core.filter (fun s => dot (d.a s) x = 0)).card ≤ 3 := by
  classical
  by_contra hgt
  push Not at hgt
  set G := sp.core.filter (fun s => dot (d.a s) x = 0)
  have hmemG : ∀ s ∈ G, s ∈ sp.core ∧ dot (d.a s) x = 0 := fun s hs => Finset.mem_filter.mp hs
  obtain ⟨s₀, hs₀⟩ : G.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨hs₀c, hs₀x⟩ := hmemG s₀ hs₀
  -- all members share the plane of one half with `s₀`
  have hAll : (∀ s ∈ G, sp.plane u s = sp.plane u s₀) ∨ (∀ s ∈ G, sp.plane v s = sp.plane v s₀) := by
    by_contra! hc
    obtain ⟨⟨s₁, hs₁, hu₁⟩, ⟨s₂, hs₂, hv₂⟩⟩ := hc
    obtain ⟨hs₁c, hs₁x⟩ := hmemG s₁ hs₁
    obtain ⟨hs₂c, hs₂x⟩ := hmemG s₂ hs₂
    have h10 : s₁ ≠ s₀ := by rintro rfl; exact hu₁ rfl
    have h20 : s₂ ≠ s₀ := by rintro rfl; exact hv₂ rfl
    have hv₁ : sp.plane v s₁ = sp.plane v s₀ :=
      (sp.pair_shares h12 hxR hx s₁ s₀ hs₁c hs₀c h10 hs₁x hs₀x).resolve_left hu₁
    have hu₂ : sp.plane u s₂ = sp.plane u s₀ :=
      (sp.pair_shares h12 hxR hx s₂ s₀ hs₂c hs₀c h20 hs₂x hs₀x).resolve_right hv₂
    have h12' : s₁ ≠ s₂ := by rintro rfl; exact hu₁ hu₂
    rcases sp.pair_shares h12 hxR hx s₁ s₂ hs₁c hs₂c h12' hs₁x hs₂x with h | h
    · exact hu₁ (h.trans hu₂)
    · exact hv₂ (h.symm.trans hv₁)
  -- the common plane is killed by the group and by an exceptional label
  have hBound : ∀ h : Vec 8 F, (h = u ∨ h = v) → (∀ s ∈ G, sp.plane h s = sp.plane h s₀) →
      finrank F (sp.plane h s₀) = 2 → G.card ≤ 4 := by
    intro h hh hsh hdim
    obtain ⟨e, he, heh⟩ := sp.exceptional_on_half h hh
    have heE : e ∉ E := by rcases he with rfl | rfl; exacts [sp.h1E, sp.h2E]
    have heG : e ∉ G := fun hg => by
      have := ((sp.mem_core e).mp (hmemG e hg).1)
      rcases he with rfl | rfl
      · exact this.2.1 rfl
      · exact this.2.2 rfl
    have hLow := zorn_two_subspace_support_lower d (sp.plane h s₀) hdim.ge
    have hSub : subspaceSupport d.a (sp.plane h s₀) ⊆ ((Finset.univ \ E) \ G).erase e := by
      intro t ht
      obtain ⟨w, hw, hne'⟩ := (mem_subspaceSupport _ _ _).mp ht
      have htW : t ∈ subspaceSupport d.a (labelKernel d.a E) :=
        (mem_subspaceSupport _ _ _).mpr ⟨w, hw.1.1, hne'⟩
      rw [sp.fr.supp] at htW
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_sdiff.mpr ⟨htW, fun htG => ?_⟩⟩
      · rintro rfl; exact hne' (heh w hw.1)
      · rw [← hsh t htG] at hw
        exact hne' hw.2
    have hGsub : G ⊆ Finset.univ \ E := fun s hs => sp.core_sub (hmemG s hs).1
    have hmemE : e ∈ (Finset.univ \ E) \ G := Finset.mem_sdiff.mpr ⟨by simpa using heE, heG⟩
    have hpos : 0 < ((Finset.univ \ E) \ G).card := Finset.card_pos.mpr ⟨e, hmemE⟩
    have hCard : (((Finset.univ \ E) \ G).erase e).card + 1 + G.card = 13 := by
      rw [Finset.card_erase_of_mem hmemE]
      rw [Finset.card_sdiff_of_subset hGsub, sp.fr.local_card] at hpos ⊢
      omega
    have := Finset.card_le_card hSub
    omega
  have hG4 : G.card = 4 := by
    rcases hAll with h | h
    · have := hBound u (Or.inl rfl) h (sp.plane_finrank_u s₀ hs₀c); omega
    · have := hBound v (Or.inr rfl) h (sp.plane_finrank_v s₀ hs₀c); omega
  -- seven active labels at `x`
  have hAct : (activeLabels d x).card = 7 := by
    rw [sp.active_at_radical hxR]
    have h := Finset.card_filter_add_card_filter_not (s := sp.core)
      (fun s => dot (d.a s) x = 0)
    rw [sp.core_card] at h
    change G.card + _ = 11 at h
    simp only [ne_eq]
    omega
  exact zorn_null_not_seven_active h12 d x hx (sp.sing x hxR) hAct

/-- **A small group.** Some core label `i` has a nonzero root `x` on the radical at which at most
one other core label vanishes. -/
theorem exists_small_group [DecidableEq F] (h12 : ZornSingularThreeUsesTwelve F)
    (sp : FiveSparse d E u v e₁ e₂ y z) :
    ∃ i ∈ sp.core, ∃ x ∈ pairOrthogonal (labelKernel d.a E) u v, x ≠ 0 ∧ dot (d.a i) x = 0 ∧
      (sp.core.filter (fun s => dot (d.a s) x = 0)).card ≤ 2 := by
  classical
  set R := pairOrthogonal (labelKernel d.a E) u v
  have hRoot : ∀ t : Fin 18, ∃ x ∈ R, x ≠ 0 ∧ dot (d.a t) x = 0 := fun t =>
    pencil_exists_nonzero_root R sp.fr.rad2 (d.a t)
  choose r hrR hr0 hrt using hRoot
  set G : Fin 18 → Finset (Fin 18) := fun t => sp.core.filter (fun s => dot (d.a s) (r t) = 0)
  have hSame : ∀ s ∈ sp.core, ∀ t, s ∈ G t → G s = G t := by
    intro s hs t hst
    have hst' : dot (d.a s) (r t) = 0 := (Finset.mem_filter.mp hst).2
    have h1 := finrank_inf_dot_ker R (d.a s) (sp.core_nonzero_on_radical s hs)
    rw [sp.fr.rad2] at h1
    obtain ⟨c, hc⟩ := proportional_of_finrank_one (K := R ⊓ LinearMap.ker (dotLinear (d.a s)))
      (by omega) (x := r t) ⟨hrR t, hst'⟩ (hr0 t) ⟨hrR s, hrt s⟩
    ext s'
    simp only [G, Finset.mem_filter]
    rw [hc]
    have hc0 : c ≠ 0 := by rintro rfl; rw [zero_smul] at hc; exact hr0 s hc
    rw [fiveCircuit_dot_smul_right, mul_eq_zero, or_iff_right hc0]
  by_contra! hall
  have hThree : ∀ t ∈ sp.core, (G t).card = 3 := by
    intro t ht
    have h1 : (G t).card ≤ 3 := sp.group_le_three h12 (hrR t) (hr0 t)
    have h2 : 2 < (G t).card := hall t ht (r t) (hrR t) (hr0 t) (hrt t)
    omega
  have hSum := Finset.card_eq_sum_card_image G sp.core
  rw [sp.core_card] at hSum
  have hFib : ∀ g ∈ sp.core.image G, (sp.core.filter (fun a => G a = g)).card = 3 := by
    intro g hg
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hg
    have : sp.core.filter (fun a => G a = G t) = G t := by
      ext s
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hs, he⟩
        rw [← he]
        exact Finset.mem_filter.mpr ⟨hs, hrt s⟩
      · intro hs
        exact ⟨(Finset.mem_filter.mp hs).1, hSame s (Finset.mem_filter.mp hs).1 t hs⟩
    rw [this, hThree t ht]
  rw [Finset.sum_congr rfl hFib, Finset.sum_const, smul_eq_mul] at hSum
  omega

end FiveSparse

end OctonionRank
