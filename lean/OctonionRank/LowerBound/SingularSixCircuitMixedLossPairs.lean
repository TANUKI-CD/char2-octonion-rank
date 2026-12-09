import OctonionRank.LowerBound.SingularSixCircuitMixedFacts

namespace OctonionRank

open Module
open scoped Classical

variable {F : Type*} [Field F]

section Pairs

variable [CharP F 2] [IsAlgClosed F] (h12 : ZornSingularThreeUsesTwelve F) (h5 : ZornNoFiveCircuit F)
  (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (S : Finset (Fin 18))
  (hS : ZornSixLabelCircuit d.a S) (hL : canonicalLocal d = Finset.univ \ S)
  (y0 : Vec 8 F) (hy0 : y0 ≠ 0) (hy0Q : zornNorm y0 = 0)
  (hy0L : ∀ t ∉ S, dot (d.b t) y0 = 0) (hy0c : ∀ i : Fin 8, i ≠ 6 → y0 i = 0)

/-- Pencil data of a set of local labels: two independent points where all of them vanish. -/
def IsPencilGroup (J : Finset (Fin 18)) : Prop :=
  J ⊆ canonicalLocal d ∧ ∃ x₁ x₂ : Fin 3 → F, MinorIndependent x₁ x₂ ∧
    (∀ t ∈ J, dot (d.a t) ((canonicalSingularThree : Matrix (Fin 8) (Fin 3) F).mulVec x₁) = 0) ∧
    (∀ t ∈ J, dot (d.a t) ((canonicalSingularThree : Matrix (Fin 8) (Fin 3) F).mulVec x₂) = 0)

include hL hy0 hy0L hy0c in
/-- Second inputs of disjoint `G`-loss groups together with `y₀` are independent vectors of the
scalar-pairing space. -/
theorem mixed_gloss_independent {k : ℕ} (J : Fin k → Finset (Fin 18))
    (hJ : ∀ i, IsPencilGroup d (J i)) (hdisj : ∀ i j, i ≠ j → Disjoint (J i) (J j))
    (hb1 : finrank F (labelKernel d.b (canonicalLocal d)) = 1)
    (h2 : ∀ i, 2 ≤ finrank F (labelKernel d.b (canonicalLocal d \ J i))) :
    ∃ v : Option (Fin k) → Vec 8 F, LinearIndependent F v ∧ (∀ o, v o ∈ scalarPairingSpace) ∧
      v none = y0 ∧ ∀ i, v (some i) ∈ labelKernel d.b (canonicalLocal d \ J i) := by
  have hpick (i : Fin k) : ∃ y ∈ labelKernel d.b (canonicalLocal d \ J i), ∃ t ∈ canonicalLocal d,
      dot (d.b t) y ≠ 0 := by
    by_contra hc
    push Not at hc
    have hle : labelKernel d.b (canonicalLocal d \ J i) ≤ labelKernel d.b (canonicalLocal d) :=
      fun y hy => (mem_labelKernel _ _ _).mpr (fun t ht => hc y hy t ht)
    have := Submodule.finrank_mono hle
    have := h2 i
    omega
  choose y hy t ht hyt using hpick
  have htJ (i : Fin k) : t i ∈ J i := by
    by_contra hn
    exact hyt i ((mem_labelKernel _ _ _).mp (hy i) (t i) (Finset.mem_sdiff.mpr ⟨ht i,hn⟩))
  let v : Option (Fin k) → Vec 8 F := fun o => match o with
    | none => y0
    | some i => y i
  have hy0b (s : Fin 18) (hs : s ∈ canonicalLocal d) : dot (d.b s) y0 = 0 :=
    hy0L s (local_disjoint_circuit d S hL s hs)
  refine ⟨v,?_,fun o => ?_,rfl,fun i => hy i⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsome (i : Fin k) : c (some i) = 0 := by
      have h := congrArg (dot (d.b (t i))) hc
      have hlin : dot (d.b (t i)) (∑ o, c o • v o) = ∑ o, c o * dot (d.b (t i)) (v o) := by
        simp only [dot,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
      rw [hlin,show dot (d.b (t i)) 0 = 0 by simp [dot]] at h
      rw [Fintype.sum_option,Finset.sum_eq_single i] at h
      · have h0 : dot (d.b (t i)) (v none) = 0 := hy0b _ (ht i)
        rw [h0,mul_zero,zero_add] at h
        exact (mul_eq_zero.mp h).resolve_right (hyt i)
      · intro j _ hji
        have : dot (d.b (t i)) (y j) = 0 := by
          apply (mem_labelKernel _ _ _).mp (hy j)
          refine Finset.mem_sdiff.mpr ⟨ht i,fun hm => ?_⟩
          exact Finset.disjoint_left.mp (hdisj i j (Ne.symm hji)) (htJ i) hm
        change c (some j) * dot (d.b (t i)) (y j) = 0
        rw [this,mul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hnone : c none = 0 := by
      rw [Fintype.sum_option] at hc
      simp only [hsome,zero_smul,Finset.sum_const_zero,add_zero] at hc
      exact (smul_eq_zero.mp hc).resolve_right hy0
    intro o
    cases o with
    | none => exact hnone
    | some i => exact hsome i
  · cases o with
    | none =>
      exact ⟨hy0c 1 (by decide),hy0c 2 (by decide),hy0c 3 (by decide),hy0c 7 (by decide)⟩
    | some i =>
      obtain ⟨_,x₁,x₂,hx,h₁,h₂⟩ := hJ i
      exact (zorn_local_pencil_kernels d (J i) hx h₁ h₂).2.1 (y i) (hy i)

include hL hy0 hy0L hy0c in
/-- At most three disjoint groups have a `G`-loss. -/
theorem mixed_gloss_at_most_three (J : Fin 4 → Finset (Fin 18))
    (hJ : ∀ i, IsPencilGroup d (J i)) (hdisj : ∀ i j, i ≠ j → Disjoint (J i) (J j))
    (hb1 : finrank F (labelKernel d.b (canonicalLocal d)) = 1)
    (h2 : ∀ i, 2 ≤ finrank F (labelKernel d.b (canonicalLocal d \ J i))) : False := by
  obtain ⟨v,hv,hvP,_,_⟩ := mixed_gloss_independent d S hL y0 hy0 hy0L hy0c J hJ hdisj hb1 h2
  have hle : Submodule.span F (Set.range v) ≤ scalarPairingSpace := by
    rw [Submodule.span_le]; rintro _ ⟨o,rfl⟩; exact hvP o
  have h1 := finrank_span_eq_card hv
  have h2 := (Submodule.finrank_mono hle).trans scalarPairingSpace_finrank_le
  rw [h1] at h2
  simp at h2

include h12 hS hL hy0 hy0L hy0c in
/-- Two disjoint `G`-loss groups have at least six labels together. -/
theorem mixed_gloss_pair (J₁ J₂ : Finset (Fin 18)) (hJ₁ : IsPencilGroup d J₁) (hJ₂ : IsPencilGroup d J₂)
    (hdisj : Disjoint J₁ J₂)
    (hb1 : finrank F (labelKernel d.b (canonicalLocal d)) = 1)
    (h₁ : 2 ≤ finrank F (labelKernel d.b (canonicalLocal d \ J₁)))
    (h₂ : 2 ≤ finrank F (labelKernel d.b (canonicalLocal d \ J₂))) :
    6 ≤ J₁.card + J₂.card := by
  let J : Fin 2 → Finset (Fin 18) := ![J₁,J₂]
  obtain ⟨v,hv,hvP,hv0,hvJ⟩ := mixed_gloss_independent d S hL y0 hy0 hy0L hy0c J
    (fun i => by fin_cases i <;> assumption)
    (fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all [J,disjoint_comm]) hb1
    (fun i => by fin_cases i <;> assumption)
  let Y := Submodule.span F (Set.range v)
  have hYP : Y ≤ scalarPairingSpace := by
    rw [Submodule.span_le]; rintro _ ⟨o,rfl⟩; exact hvP o
  have hY3 : finrank F Y = 3 := by rw [finrank_span_eq_card hv]; simp
  have hYS : TotallySingular Y := fun y hy => zornNorm_of_scalar_coords y (hYP hy)
  let G := (d.toZornTrilinear.swapSecondThird.swapFirstSecond.toCoordinate).toZornTrilinear.swapSecondThird.swapFirstSecond.toCoordinate
  have hGa : G.a = d.b := zorn_cycle_cycle_a d
  have h12G := h12 G Y hY3 hYS
  rw [hGa] at h12G
  have hsub : subspaceSupport d.b Y ⊆ Finset.univ \ (canonicalLocal d \ (J₁ ∪ J₂)) := by
    intro t ht
    obtain ⟨y,hy,hyt⟩ := (mem_subspaceSupport _ _ _).mp ht
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun htm => hyt ?_⟩
    obtain ⟨htL,htJ⟩ := Finset.mem_sdiff.mp htm
    have hker : Y ≤ labelKernel d.b {t} := by
      rw [Submodule.span_le]
      rintro _ ⟨o,rfl⟩
      refine (mem_labelKernel _ _ _).mpr (fun s hs => ?_)
      rw [Finset.mem_singleton.mp hs]
      cases o with
      | none => rw [hv0]; exact hy0L t (local_disjoint_circuit d S hL t htL)
      | some i =>
        apply (mem_labelKernel _ _ _).mp (hvJ i) t
        refine Finset.mem_sdiff.mpr ⟨htL,fun hm => htJ ?_⟩
        fin_cases i
        · exact Finset.mem_union_left _ hm
        · exact Finset.mem_union_right _ hm
    exact (mem_labelKernel _ _ _).mp (hker hy) t (Finset.mem_singleton_self t)
  have hc := Finset.card_le_card hsub
  have hLc : (canonicalLocal d).card = 12 := by
    rw [hL,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,hS.1]
  have hsubJ : J₁ ∪ J₂ ⊆ canonicalLocal d := Finset.union_subset hJ₁.1 hJ₂.1
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,
    Finset.card_sdiff_of_subset hsubJ,hLc,Finset.card_union_of_disjoint hdisj] at hc
  omega

include h12 h5 hS hL hy0 hy0Q hy0L hy0c in
/-- Six-term case: two disjoint `F`-loss groups have at least six labels together. -/
theorem mixed_six_floss_pair (hy0S : activeVectorLabels d.b y0 = S)
    (hcL : finrank F (labelKernel d.c (canonicalLocal d)) = 0)
    (J₁ J₂ : Finset (Fin 18)) (hJ₁ : IsPencilGroup d J₁) (hJ₂ : IsPencilGroup d J₂)
    (hdisj : Disjoint J₁ J₂)
    (h₁ : 1 ≤ finrank F (labelKernel d.c (canonicalLocal d \ J₁)))
    (h₂ : 1 ≤ finrank F (labelKernel d.c (canonicalLocal d \ J₂))) :
    6 ≤ J₁.card + J₂.card := by
  by_contra hlt
  push Not at hlt
  obtain ⟨hJ₁L,a₁,a₂,ha,ha₁,ha₂⟩ := hJ₁
  obtain ⟨hJ₂L,b₁,b₂,hb,hb₁,hb₂⟩ := hJ₂
  have hz₁c := (zorn_local_pencil_kernels d J₁ ha ha₁ ha₂).2.2.2
  have hz₂c := (zorn_local_pencil_kernels d J₂ hb hb₁ hb₂).2.2.2
  obtain ⟨z₁,hz₁,hz₁0⟩ := exists_ne_zero_of_finrank_pos _ h₁
  obtain ⟨z₂,hz₂,hz₂0⟩ := exists_ne_zero_of_finrank_pos _ h₂
  have hy0Sne (t : Fin 18) (ht : t ∈ S) : dot (d.b t) y0 ≠ 0 := by
    rw [← hy0S] at ht; exact (mem_activeVectorLabels _ _ _).mp ht
  obtain ⟨t0,ht0⟩ : S.Nonempty := Finset.card_pos.mp (by rw [hS.1]; decide)
  -- a covector of the vector space supported on local labels with a circuit zero is short
  have hshort (z : Vec 8 F) (hzc : z 0 = 0 ∧ z 1 = 0 ∧ z 2 = 0 ∧ z 6 = 0) (hz0 : z ≠ 0) (T : Finset (Fin 18))
      (hT : T ⊆ canonicalLocal d) (hTc : T.card ≤ 5) (hzT : ∀ t ∈ canonicalLocal d, t ∉ T → dot (d.c t) z = 0)
      (hzt0 : dot (d.c t0) z = 0) : False := by
    have hS0 := zorn_circuit_contraction_all_or_none d S hS y0 z hy0L hy0Sne
      (fun x => zorn_e6_contraction_zero x y0 z hy0c hzc) t0 ht0 hzt0
    have hsub : activeVectorLabels d.c z ⊆ T := by
      intro t ht
      have ht' := (mem_activeVectorLabels _ _ _).mp ht
      by_contra htT
      by_cases htS : t ∈ S
      · exact ht' (hS0 t htS)
      · have htL : t ∈ canonicalLocal d := by rw [hL]; simp [htS]
        exact ht' (hzT t htL htT)
    exact mixed_six_no_short_output h12 h5 d S hS hL y0 hy0 hy0Q hy0S z hz0
      (zornNorm_of_vector_coords z hzc) (hsub.trans hT) ((Finset.card_le_card hsub).trans hTc)
  have hzT₁ : ∀ t ∈ canonicalLocal d, t ∉ J₁ → dot (d.c t) z₁ = 0 := fun t ht htJ =>
    (mem_labelKernel _ _ _).mp hz₁ t (Finset.mem_sdiff.mpr ⟨ht,htJ⟩)
  have hzT₂ : ∀ t ∈ canonicalLocal d, t ∉ J₂ → dot (d.c t) z₂ = 0 := fun t ht htJ =>
    (mem_labelKernel _ _ _).mp hz₂ t (Finset.mem_sdiff.mpr ⟨ht,htJ⟩)
  have hc₁ : dot (d.c t0) z₁ ≠ 0 := fun h0 => hshort z₁ (hz₁c z₁ hz₁) hz₁0 J₁ hJ₁L (by omega) hzT₁ h0
  have hc₂ : dot (d.c t0) z₂ ≠ 0 := fun h0 => hshort z₂ (hz₂c z₂ hz₂) hz₂0 J₂ hJ₂L (by omega) hzT₂ h0
  let w := dot (d.c t0) z₂ • z₁ - dot (d.c t0) z₁ • z₂
  have hdotw (t : Fin 18) : dot (d.c t) w = dot (d.c t0) z₂ * dot (d.c t) z₁ - dot (d.c t0) z₁ * dot (d.c t) z₂ := by
    simp only [w,dot,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl (fun _ _ => by ring)
  have hwc : w 0 = 0 ∧ w 1 = 0 ∧ w 2 = 0 ∧ w 6 = 0 := by
    obtain ⟨a0,a1,a2,a6⟩ := hz₁c z₁ hz₁
    obtain ⟨b0,b1,b2,b6⟩ := hz₂c z₂ hz₂
    simp [w,a0,a1,a2,a6,b0,b1,b2,b6]
  -- `z₁` is active somewhere on `J₁`
  obtain ⟨t1,ht1J,ht1⟩ : ∃ t ∈ J₁, dot (d.c t) z₁ ≠ 0 := by
    by_contra hc
    push Not at hc
    have hzL : z₁ ∈ labelKernel d.c (canonicalLocal d) :=
      (mem_labelKernel _ _ _).mpr (fun t ht => by
        by_cases htJ : t ∈ J₁
        · exact hc t htJ
        · exact hzT₁ t ht htJ)
    have := Submodule.finrank_mono (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hzL))
    rw [finrank_span_singleton hz₁0] at this
    omega
  have hw0 : w ≠ 0 := by
    intro h0
    have hz : dot (d.c t1) w = 0 := by rw [h0]; simp [dot]
    have hz2t : dot (d.c t1) z₂ = 0 := hzT₂ t1 (hJ₁L ht1J) (Finset.disjoint_left.mp hdisj ht1J)
    rw [hdotw,hz2t,mul_zero,sub_zero] at hz
    exact mul_ne_zero hc₂ ht1 hz
  apply hshort w hwc hw0 (J₁ ∪ J₂) (Finset.union_subset hJ₁L hJ₂L)
    ((Finset.card_union_le _ _).trans (by omega))
  · intro t ht htJ
    rw [hdotw,hzT₁ t ht (fun h => htJ (Finset.mem_union_left _ h)),
      hzT₂ t ht (fun h => htJ (Finset.mem_union_right _ h))]
    ring
  · rw [hdotw]; ring

include h5 hS hL hy0 hy0Q hy0L hy0c in
/-- Four-term case: groups of at most two labels have no `F`-loss. -/
theorem mixed_four_no_floss (hy04 : (activeVectorLabels d.b y0).card = 4)
    (J : Finset (Fin 18)) (hJ : IsPencilGroup d J) (hJ2 : J.card ≤ 2)
    (h₁ : 1 ≤ finrank F (labelKernel d.c (canonicalLocal d \ J))) : False := by
  obtain ⟨hJL,x₁,x₂,hx,hx₁,hx₂⟩ := hJ
  have hzc := (zorn_local_pencil_kernels d J hx hx₁ hx₂).2.2.2
  obtain ⟨z,hz,hz0⟩ := exists_ne_zero_of_finrank_pos _ h₁
  obtain ⟨hA,_,_⟩ := zorn_five_wise_all_modes h5 d
  have hContr : ∀ x : Vec 8 F, ∑ t, dot (d.a t) x * dot (d.b t) y0 * dot (d.c t) z = 0 := by
    intro x
    rw [← zorn_dot_decomposition d]
    exact zorn_e6_contraction_zero x y0 z hy0c (hzc z hz)
  have hDis := zorn_zero_contraction_short_supports_disjoint d hA y0 z hContr (Or.inl (by omega))
  have hsub : activeVectorLabels d.c z ⊆ J ∪ (S \ activeVectorLabels d.b y0) := by
    intro t ht
    have ht' := (mem_activeVectorLabels _ _ _).mp ht
    by_cases htS : t ∈ S
    · refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨htS,fun hy => ?_⟩)
      exact Finset.disjoint_left.mp hDis hy ht
    · have htL : t ∈ canonicalLocal d := by rw [hL]; simp [htS]
      by_contra hn
      exact ht' ((mem_labelKernel _ _ _).mp hz t (Finset.mem_sdiff.mpr ⟨htL,fun h => hn (Finset.mem_union_left _ h)⟩))
  have hcard : (activeVectorLabels d.c z).card ≤ 4 := by
    refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
    rw [Finset.card_sdiff_of_subset (mixed_y0_support_sub d S hL y0 hy0L),hS.1,hy04]
    omega
  have hzQ := zornNorm_of_vector_coords z (hzc z hz)
  obtain ⟨D,x,hx',hx0,hxD⟩ := zorn_output_as_first d z hz0 hzQ
  have h4 := zorn_nonzero_first_active_card_lower D hx'
  rw [hxD] at h4
  obtain ⟨E,x',y',hx'',hx'0,hy',hy'0,hxE,hyE⟩ := zorn_output_second_pair d z y0 hz0 hzQ hy0 hy0Q
  apply zorn_opposite_short_supports_intersect E hx'' hy' hx'0 hy'0 (by rw [hxE]; omega) (by rw [hyE]; exact hy04)
  rw [hxE,hyE]; exact hDis.symm

end Pairs

end OctonionRank
