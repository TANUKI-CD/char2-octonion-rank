import OctonionRank.LowerBound.FourCircuitSlices

/-! The case of a four-label circuit whose radical `R` is totally singular. Fix a label `t`
outside the circuit and the radical plane `P = R ∩ ker t`. The labels vanishing on `P` form
the group of `t`. A singleton group contradicts the thirteen-label obstruction with all labels
active, a group of two contradicts it with one inactive label and the sparse input given by
the twelve-label singular three-space, and a larger group gives three null vectors of the
annihilator that are pairwise non-orthogonal. -/

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

omit [Field F] in
/-- Label annihilators reverse inclusions. -/
theorem four_circuit_labelKernel_antitone [Field F] (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    {T T' : Finset (Fin 18)} (h : T ⊆ T') : labelKernel d.a T' ≤ labelKernel d.a T := fun _ hx =>
  (mem_labelKernel _ _ _).mpr fun i hi => (mem_labelKernel _ _ _).mp hx i (h hi)

variable [CharP F 2] [IsAlgClosed F]

/-- With a totally singular radical, a plane of the radical, a null vector `e` in the
annihilator of the circuit with `i`, and a null vector `e'` there orthogonal to `e`, cannot be
separated by two labels vanishing on the plane as described. -/
theorem four_circuit_singular_radical_orthogonal_nulls_impossible
    (h13 : ZornNoThirteenLabelSingularFour F) (h12 : ZornSingularThreeUsesTwelve F)
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (S : Finset (Fin 18))
    (hS : S.card = 4) (hRank : finrank F (labelSpan (F := F) d.a S) = 3)
    (hA : ∀ r ∈ fourCircuitRadical d S, zornNorm r = 0)
    (P : Submodule F (Vec 8 F)) (hPR : P ≤ fourCircuitRadical d S) (hP : finrank F P = 2)
    (i : Fin 18) (hi : i ∉ S) (e e' : Vec 8 F)
    (he : e ∈ labelKernel d.a (S ∪ {i})) (he' : e' ∈ labelKernel d.a (S ∪ {i}))
    (hP_i : P ≤ labelKernel d.a (S ∪ {i}))
    (hne : zornNorm e = 0) (hne' : zornNorm e' = 0) (hee' : zornPolar e e' = 0)
    (g g' : Fin 18) (hgP : ∀ r ∈ P, dot (d.a g) r = 0) (hg'P : ∀ r ∈ P, dot (d.a g') r = 0)
    (hge : dot (d.a g) e = 0) (hge' : dot (d.a g) e' ≠ 0) (hg'e : dot (d.a g') e ≠ 0) : False := by
  classical
  obtain ⟨hR,hRW,hOrth,hW⟩ := four_circuit_radical_facts d S hS hRank
  have hDis : Disjoint S {i} := Finset.disjoint_singleton_right.mpr hi
  have hSupp := four_circuit_extended_annihilator_support h12 d S {i} hS hRank hDis (by simp)
  have hCard : (Finset.univ \ (S ∪ {i})).card = 13 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,
      Finset.card_union_of_disjoint hDis,hS,Finset.card_singleton]
  have hKW := four_circuit_labelKernel_union_le d S {i}
  have heP : e ∉ P := fun h => hg'e (hg'P e h)
  have he'P : e' ∉ P ⊔ Submodule.span F {e} := by
    intro h
    obtain ⟨r,hr,v,hv,rfl⟩ := Submodule.mem_sup.mp h
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hv
    apply hge'
    change dotLinear (d.a g) (r + c • e) = 0
    rw [map_add,map_smul]
    change dot (d.a g) r + c * dot (d.a g) e = 0
    rw [hgP r hr,hge,mul_zero,add_zero]
  let K := P ⊔ Submodule.span F {e} ⊔ Submodule.span F {e'}
  have hKdim : finrank F K = 4 := by
    change finrank F ↥(P ⊔ Submodule.span F {e} ⊔ Submodule.span F {e'}) = 4
    rw [Submodule.finrank_sup_span_singleton he'P,Submodule.finrank_sup_span_singleton heP,hP]
  have hKle : K ≤ labelKernel d.a (S ∪ {i}) :=
    sup_le (sup_le hP_i (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr he)))
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr he'))
  have hTS : TotallySingular K := by
    intro x hx
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨r,hr,w,hw,rfl⟩ := Submodule.mem_sup.mp hu
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hw
    obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hv
    have hre := hOrth r (hPR hr) e (hKW he)
    have hre' := hOrth r (hPR hr) e' (hKW he')
    rw [zornNorm_add,zornNorm_add,zornNorm_smul,zornNorm_smul,hA r (hPR hr),hne,hne',
      zornPolar_add_left]
    simp only [zornPolar_smul_left,zornPolar_smul_right,hre,hre',hee']
    ring
  have hLow := four_circuit_singular_four_support_lower h13 d K hKdim hTS
  have hMono := Finset.card_le_card (subspaceSupport_mono d.a hKle)
  rw [hSupp,hCard] at hMono
  omega

/-- A four-label circuit cannot have a totally singular radical. -/
theorem four_circuit_singular_radical_impossible
    (h13 : ZornNoThirteenLabelSingularFour F) (h12 : ZornSingularThreeUsesTwelve F)
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (S : Finset (Fin 18))
    (hS : S.card = 4) (hRank : finrank F (labelSpan (F := F) d.a S) = 3)
    (hA : ∀ r ∈ fourCircuitRadical d S, zornNorm r = 0) : False := by
  classical
  obtain ⟨hR,hRW,hOrth,hW⟩ := four_circuit_radical_facts d S hS hRank
  obtain ⟨t,ht⟩ : ∃ t, t ∉ S := by
    by_contra! h
    have := Finset.card_le_card (fun x _ => h x : (Finset.univ : Finset (Fin 18)) ⊆ S)
    rw [Finset.card_univ,Fintype.card_fin,hS] at this
    omega
  obtain ⟨hKt,hSuppt,hSupDim,hInf⟩ := four_circuit_single_kernel_facts h13 h12 d S hS hRank t ht
  set P := fourCircuitRadical d S ⊓ labelKernel d.a (S ∪ {t}) with hPdef
  have hPR : P ≤ fourCircuitRadical d S := inf_le_left
  let G := (Finset.univ \ S).filter fun s => ∀ r ∈ P, dot (d.a s) r = 0
  have hG (s : Fin 18) : s ∈ G ↔ s ∉ S ∧ ∀ r ∈ P, dot (d.a s) r = 0 := by simp [G]
  have htG : t ∈ G := (hG t).mpr ⟨ht,fun r hr => (mem_labelKernel _ _ _).mp hr.2 t (by simp)⟩
  -- a point of the plane activating every label outside the group
  obtain ⟨x,hxP,hxAct⟩ := exists_pencil_input_realizing_support d.a P hInf
  have hxActive (i : Fin 18) (hi : i ∉ S) (hiG : i ∉ G) : dot (d.a i) x ≠ 0 := by
    have hiSupp : i ∈ subspaceSupport d.a P := by
      apply (mem_subspaceSupport _ _ _).mpr
      by_contra! hc
      exact hiG ((hG i).mpr ⟨hi,hc⟩)
    rw [← hxAct] at hiSupp
    exact (mem_activeVectorLabels _ _ _).mp hiSupp
  have hxGroup (i : Fin 18) (hiG : i ∈ G) : dot (d.a i) x = 0 := ((hG i).mp hiG).2 x hxP
  have hxt : dot (d.a t) x = 0 := hxGroup t htG
  have hx0 : zornNorm x = 0 := hA x (hPR hxP)
  -- the plane lies in the annihilator of the circuit with any two labels of the group
  have hPair (i j : Fin 18) (hiG : i ∈ G) (hjG : j ∈ G) : P ≤ labelKernel d.a (S ∪ {i,j}) := by
    intro r hr
    refine (mem_labelKernel _ _ _).mpr fun k hk => ?_
    rcases Finset.mem_union.mp hk with hk | hk
    · exact (mem_labelKernel _ _ _).mp (hRW (hPR hr)) k hk
    · rcases Finset.mem_insert.mp hk with rfl | hk
      · exact ((hG k).mp hiG).2 r hr
      · rw [Finset.mem_singleton.mp hk]
        exact ((hG j).mp hjG).2 r hr
  have hPairPZ (i j : Fin 18) (hiG : i ∈ G) (hjG : j ∈ G) (hij : i ≠ j) :
      ∀ x ∈ labelKernel d.a (S ∪ {i,j}), ∀ y ∈ labelKernel d.a (S ∪ {i,j}), zornPolar x y = 0 := by
    have hi : i ∉ S := ((hG i).mp hiG).1
    have hj : j ∉ S := ((hG j).mp hjG).1
    have hDis : Disjoint S {i,j} := by
      rw [Finset.disjoint_insert_right,Finset.disjoint_singleton_right]
      exact ⟨hi,hj⟩
    have hDim := four_circuit_extended_annihilator_finrank h12 d S {i,j} hS hRank hDis
      (by rw [Finset.card_pair hij]; omega)
    rw [Finset.card_pair hij] at hDim
    have hInfLe : P ≤ labelKernel d.a (S ∪ {i,j}) ⊓ fourCircuitRadical d S :=
      le_inf (hPair i j hiG hjG) hPR
    have hInfDim := Submodule.finrank_mono hInfLe
    have hSI := Submodule.finrank_sup_add_finrank_inf_eq (labelKernel d.a (S ∪ {i,j}))
      (fourCircuitRadical d S)
    exact four_circuit_polar_zero_of_sup_le hOrth hR (four_circuit_labelKernel_union_le d S _)
      (by omega)
  have hPairDis (i j : Fin 18) (hi : i ∉ S) (hj : j ∉ S) : Disjoint S {i,j} := by
    rw [Finset.disjoint_insert_right,Finset.disjoint_singleton_right]
    exact ⟨hi,hj⟩
  have hxN : x ≠ 0 := by
    intro hx
    have h8 := zorn_two_subspace_support_lower d P (by omega)
    rw [← hxAct,hx] at h8
    have hEmpty : activeVectorLabels d.a (0 : Vec 8 F) = ∅ := by
      ext i
      simp [mem_activeVectorLabels,dot]
    rw [hEmpty,Finset.card_empty] at h8
    omega
  rcases Nat.lt_or_ge (G.erase t).card 2 with hSmall | hBig
  · rcases (show (G.erase t).card = 0 ∨ (G.erase t).card = 1 by omega) with h0 | h1
    · -- the group of `t` is a singleton
      have hGt : ∀ i ∈ G, i = t := by
        intro i hi
        by_contra hne
        have : i ∈ G.erase t := Finset.mem_erase.mpr ⟨hne,hi⟩
        rw [Finset.card_eq_zero.mp h0] at this
        exact Finset.notMem_empty i this
      exact four_circuit_single_kernel_all_active_impossible h13 h12 d S hS hRank t ht x
        (hPR hxP) hxt hxN hx0 (fun i hi hit => hxActive i hi (fun hiG => hit (hGt i hiG)))
    · -- the group of `t` has exactly two labels
      obtain ⟨s,hs⟩ := Finset.card_eq_one.mp h1
      have hsE : s ∈ G.erase t := hs ▸ Finset.mem_singleton_self s
      obtain ⟨hst,hsG⟩ := Finset.mem_erase.mp hsE
      have hsS : s ∉ S := ((hG s).mp hsG).1
      have hGst : ∀ i ∈ G, i = t ∨ i = s := by
        intro i hi
        by_cases hit : i = t
        · exact Or.inl hit
        · have : i ∈ G.erase t := Finset.mem_erase.mpr ⟨hit,hi⟩
          rw [hs] at this
          exact Or.inr (Finset.mem_singleton.mp this)
      have hSparse := four_circuit_pair_kernel_sparse_input h12 d S {t,s} hS hRank
        (hPairDis t s ht hsS) (Finset.card_pair (Ne.symm hst)) (hPairPZ t s htG hsG (Ne.symm hst))
      exact four_circuit_single_kernel_one_inactive_impossible h13 h12 d S hS hRank t s ht hsS hst x
        (hPR hxP) hxt hxN hx0 ((hG s).mp hsG).2
        (fun i hi hit his => hxActive i hi (fun hiG => (hGst i hiG).elim hit his)) hSparse
  · -- the group of `t` has at least three labels
    obtain ⟨s,hsE,s',hs'E,hss'⟩ := Finset.one_lt_card.mp (show 1 < (G.erase t).card by omega)
    obtain ⟨hst,hsG⟩ := Finset.mem_erase.mp hsE
    obtain ⟨hs't,hs'G⟩ := Finset.mem_erase.mp hs'E
    have hsS : s ∉ S := ((hG s).mp hsG).1
    have hs'S : s' ∉ S := ((hG s').mp hs'G).1
    have hSing (i j : Fin 18) (hiG : i ∈ G) (hjG : j ∈ G) (hij : i ≠ j) :
        TotallySingular (labelKernel d.a (S ∪ {i,j})) ∧
          subspaceSupport d.a (labelKernel d.a (S ∪ {i,j})) = Finset.univ \ (S ∪ {i,j}) := by
      obtain ⟨-,hTS,hSupp,-⟩ := four_circuit_pair_kernel_singular h12 d S {i,j} hS hRank
        (hPairDis i j ((hG i).mp hiG).1 ((hG j).mp hjG).1) (Finset.card_pair hij)
        (hPairPZ i j hiG hjG hij)
      exact ⟨hTS,hSupp⟩
    have hPick (i j k : Fin 18) (hiG : i ∈ G) (hjG : j ∈ G) (hij : i ≠ j) (hk : k ∉ S)
        (hki : k ≠ i) (hkj : k ≠ j) :
        ∃ e ∈ labelKernel d.a (S ∪ {i,j}), dot (d.a k) e ≠ 0 ∧ zornNorm e = 0 := by
      obtain ⟨hTS,hSupp⟩ := hSing i j hiG hjG hij
      have hkSupp : k ∈ subspaceSupport d.a (labelKernel d.a (S ∪ {i,j})) := by
        rw [hSupp]
        simp [hk,hki,hkj]
      obtain ⟨e,he,hn⟩ := (mem_subspaceSupport _ _ _).mp hkSupp
      exact ⟨e,he,hn,hTS e he⟩
    obtain ⟨e₁,he₁,he₁s',hn₁⟩ := hPick t s s' htG hsG (Ne.symm hst) hs'S hs't (Ne.symm hss')
    obtain ⟨e₂,he₂,he₂s,hn₂⟩ := hPick t s' s htG hs'G (Ne.symm hs't) hsS hst hss'
    obtain ⟨e₃,he₃,he₃t,hn₃⟩ := hPick s s' t hsG hs'G hss' ht (Ne.symm hst) (Ne.symm hs't)
    have hEval (i j k : Fin 18) (e : Vec 8 F) (he : e ∈ labelKernel d.a (S ∪ {i,j}))
        (hk : k = i ∨ k = j) : dot (d.a k) e = 0 :=
      (mem_labelKernel _ _ _).mp he k (by rcases hk with rfl | rfl <;> simp)
    have hSub (i j k : Fin 18) (hk : k = i ∨ k = j) :
        labelKernel d.a (S ∪ {i,j}) ≤ labelKernel d.a (S ∪ {k}) :=
      four_circuit_labelKernel_antitone d (by
        intro l hl
        rcases Finset.mem_union.mp hl with hl | hl
        · exact Finset.mem_union_left _ hl
        · rw [Finset.mem_singleton.mp hl]
          rcases hk with rfl | rfl <;> simp)
    have hPin (k : Fin 18) (hkG : k ∈ G) : P ≤ labelKernel d.a (S ∪ {k}) :=
      (hPair k k hkG hkG).trans (hSub k k k (Or.inl rfl))
    have hW₁ := four_circuit_labelKernel_union_le d S _ he₁
    have hW₂ := four_circuit_labelKernel_union_le d S _ he₂
    have hW₃ := four_circuit_labelKernel_union_le d S _ he₃
    have hPG (k : Fin 18) (hkG : k ∈ G) : ∀ r ∈ P, dot (d.a k) r = 0 := ((hG k).mp hkG).2
    apply four_circuit_three_nulls_some_orthogonal hOrth hR hRW hW hA hW₁ hW₂ hW₃ hn₁ hn₂ hn₃
    · intro h₁₂
      exact four_circuit_singular_radical_orthogonal_nulls_impossible h13 h12 d S hS hRank hA P hPR
        hInf t ht e₁ e₂ (hSub t s t (Or.inl rfl) he₁) (hSub t s' t (Or.inl rfl) he₂) (hPin t htG)
        hn₁ hn₂ h₁₂ s s' (hPG s hsG) (hPG s' hs'G) (hEval t s s e₁ he₁ (Or.inr rfl)) he₂s he₁s'
    · intro h₁₃
      exact four_circuit_singular_radical_orthogonal_nulls_impossible h13 h12 d S hS hRank hA P hPR
        hInf s hsS e₁ e₃ (hSub t s s (Or.inr rfl) he₁) (hSub s s' s (Or.inl rfl) he₃) (hPin s hsG)
        hn₁ hn₃ h₁₃ t s' (hPG t htG) (hPG s' hs'G) (hEval t s t e₁ he₁ (Or.inl rfl)) he₃t he₁s'
    · intro h₂₃
      exact four_circuit_singular_radical_orthogonal_nulls_impossible h13 h12 d S hS hRank hA P hPR
        hInf s' hs'S e₂ e₃ (hSub t s' s' (Or.inr rfl) he₂) (hSub s s' s' (Or.inr rfl) he₃)
        (hPin s' hs'G) hn₂ hn₃ h₂₃ t s (hPG t htG) (hPG s hsG) (hEval t s' t e₂ he₂ (Or.inl rfl))
        he₃t he₂s

end OctonionRank
