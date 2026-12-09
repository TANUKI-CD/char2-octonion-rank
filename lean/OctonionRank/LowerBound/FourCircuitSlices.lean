import OctonionRank.LowerBound.FourCircuitHyperbolic

/-! Label-level facts about the annihilator `W` of a four-label circuit `S` and the span `R`
of the polar duals of its normals. No label outside the circuit vanishes on `R`. A polar-zero
annihilator of the circuit with two more labels is totally singular. On the annihilator of the
circuit with one more label, the thirteen-label radical obstructions take a form that only
refers to a null vector of `R`. -/

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

/-- The span of the polar duals of the normals of a label set. For a four-label circuit it is
the polar radical of the annihilator. -/
def fourCircuitRadical (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (S : Finset (Fin 18)) :
    Submodule F (Vec 8 F) :=
  labelSpan (F := F) (fun i => polarDualCoordinates (d.a i)) S

variable [CharP F 2] [IsAlgClosed F]

/-- Dimension, inclusion, and orthogonality of the radical of a four-label circuit. -/
theorem four_circuit_radical_facts
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (S : Finset (Fin 18))
    (hS : S.card = 4) (hRank : finrank F (labelSpan (F := F) d.a S) = 3) :
    finrank F (fourCircuitRadical d S) = 3 ∧ fourCircuitRadical d S ≤ labelKernel d.a S ∧
      (∀ r ∈ fourCircuitRadical d S, ∀ w ∈ labelKernel d.a S, zornPolar r w = 0) ∧
      finrank F (labelKernel d.a S) = 5 :=
  ⟨(four_circuit_radical d S hS hRank).1,(four_circuit_radical d S hS hRank).2.1,
    (four_circuit_radical d S hS hRank).2.2,(four_circuit_annihilator_support d S hS hRank).1⟩

omit [CharP F 2] [IsAlgClosed F] in
/-- The annihilator of the circuit with further labels lies in the annihilator of the circuit. -/
theorem four_circuit_labelKernel_union_le (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (S T : Finset (Fin 18)) : labelKernel d.a (S ∪ T) ≤ labelKernel d.a S := fun _ hx =>
  (mem_labelKernel _ _ _).mpr fun i hi => (mem_labelKernel _ _ _).mp hx i (Finset.mem_union_left _ hi)

/-- No label outside a four-label circuit vanishes on its radical. -/
theorem four_circuit_label_nonzero_on_radical (h13 : ZornNoThirteenLabelSingularFour F)
    (h12 : ZornSingularThreeUsesTwelve F)
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (S : Finset (Fin 18))
    (hS : S.card = 4) (hRank : finrank F (labelSpan (F := F) d.a S) = 3)
    (t : Fin 18) (ht : t ∉ S) : ∃ r ∈ fourCircuitRadical d S, dot (d.a t) r ≠ 0 := by
  classical
  obtain ⟨hR,hRW,hOrth,hW⟩ := four_circuit_radical_facts d S hS hRank
  by_contra! hVan
  have hDis : Disjoint S {t} := Finset.disjoint_singleton_right.mpr ht
  have hK := four_circuit_extended_annihilator_finrank h12 d S {t} hS hRank hDis (by simp)
  rw [Finset.card_singleton] at hK
  have hSupp := four_circuit_extended_annihilator_support h12 d S {t} hS hRank hDis (by simp)
  set K := labelKernel d.a (S ∪ {t}) with hKdef
  have hCard : (Finset.univ \ (S ∪ {t})).card = 13 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,
      Finset.card_union_of_disjoint hDis,hS,Finset.card_singleton]
  have hRK : fourCircuitRadical d S ≤ K := fun r hr => (mem_labelKernel _ _ _).mpr fun i hi => by
    rcases Finset.mem_union.mp hi with hi | hi
    · exact (mem_labelKernel _ _ _).mp (hRW hr) i hi
    · rw [Finset.mem_singleton.mp hi]
      exact hVan r hr
  have hSup : K ⊔ fourCircuitRadical d S = K := sup_eq_left.mpr hRK
  have hPZ := four_circuit_polar_zero_of_sup_le hOrth hR (four_circuit_labelKernel_union_le d S {t})
    (by rw [hSup]; omega)
  by_cases hT : TotallySingular K
  · have := four_circuit_singular_four_support_lower h13 d K (by omega) hT
    rw [hSupp,hCard] at this
    omega
  · obtain ⟨x,hx,hn⟩ : ∃ x ∈ K, zornNorm x ≠ 0 := by
      by_contra! hc
      exact hT hc
    have := four_circuit_polar_zero_nonnull_support_lower d K (by omega) hPZ x hx hn
    rw [hSupp,hCard] at this
    omega

/-- A polar-zero annihilator of the circuit with two further labels is totally singular and is
supported on exactly the twelve remaining labels. -/
theorem four_circuit_pair_kernel_singular (h12 : ZornSingularThreeUsesTwelve F)
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (S T : Finset (Fin 18))
    (hS : S.card = 4) (hRank : finrank F (labelSpan (F := F) d.a S) = 3)
    (hDis : Disjoint S T) (hT : T.card = 2)
    (hPZ : ∀ x ∈ labelKernel d.a (S ∪ T), ∀ y ∈ labelKernel d.a (S ∪ T), zornPolar x y = 0) :
    finrank F (labelKernel d.a (S ∪ T)) = 3 ∧ TotallySingular (labelKernel d.a (S ∪ T)) ∧
      subspaceSupport d.a (labelKernel d.a (S ∪ T)) = Finset.univ \ (S ∪ T) ∧
      (subspaceSupport d.a (labelKernel d.a (S ∪ T))).card = 12 := by
  have hK := four_circuit_extended_annihilator_finrank h12 d S T hS hRank hDis (by omega)
  have hSupp := four_circuit_extended_annihilator_support h12 d S T hS hRank hDis (Or.inr hT)
  have hCard : (Finset.univ \ (S ∪ T)).card = 12 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,
      Finset.card_union_of_disjoint hDis,hS,hT]
  have hDim : finrank F (labelKernel d.a (S ∪ T)) = 3 := by omega
  refine ⟨hDim,?_,hSupp,hSupp ▸ hCard⟩
  by_contra hTS
  obtain ⟨x,hx,hn⟩ : ∃ x ∈ labelKernel d.a (S ∪ T), zornNorm x ≠ 0 := by
    by_contra! hc
    exact hTS hc
  have := four_circuit_polar_zero_nonnull_support_lower d _ (by omega) hPZ x hx hn
  rw [hSupp,hCard] at this
  omega

/-- On a totally singular annihilator of the circuit with two further labels, one opposing
family has a nonzero annihilator of the twelve remaining labels. -/
theorem four_circuit_pair_kernel_sparse_input (h12 : ZornSingularThreeUsesTwelve F)
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (S T : Finset (Fin 18))
    (hS : S.card = 4) (hRank : finrank F (labelSpan (F := F) d.a S) = 3)
    (hDis : Disjoint S T) (hT : T.card = 2)
    (hPZ : ∀ x ∈ labelKernel d.a (S ∪ T), ∀ y ∈ labelKernel d.a (S ∪ T), zornPolar x y = 0) :
    (∃ y ∈ labelKernel d.b (Finset.univ \ (S ∪ T)), y ≠ 0) ∨
      (∃ z ∈ labelKernel d.c (Finset.univ \ (S ∪ T)), z ≠ 0) := by
  obtain ⟨hDim,hTS,hSupp,hCard⟩ := four_circuit_pair_kernel_singular h12 d S T hS hRank hDis hT hPZ
  have hConcise := zorn_twelve_label_singular_three_one_opposing_rank_at_most_seven d _ hDim hTS hCard
  dsimp only at hConcise
  rw [hSupp] at hConcise
  have hSelect (v : Fin 18 → Vec 8 F) (hv : finrank F (labelSpan (F := F) v (Finset.univ \ (S ∪ T))) ≤ 7) :
      ∃ y ∈ labelKernel v (Finset.univ \ (S ∪ T)), y ≠ 0 := by
    have hD := labelKernel_finrank v (Finset.univ \ (S ∪ T))
    obtain ⟨y,hy⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := F)
      (M := labelKernel v (Finset.univ \ (S ∪ T)))).mp (by omega)
    exact ⟨y.1,y.2,fun he => hy (Subtype.ext he)⟩
  rcases hConcise with hb | hc
  · exact Or.inl (hSelect d.b hb)
  · exact Or.inr (hSelect d.c hc)

/-- The annihilator of the circuit with one further label spans the whole annihilator together
with the radical, and meets the radical in a plane. -/
theorem four_circuit_single_kernel_facts (h13 : ZornNoThirteenLabelSingularFour F)
    (h12 : ZornSingularThreeUsesTwelve F)
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (S : Finset (Fin 18))
    (hS : S.card = 4) (hRank : finrank F (labelSpan (F := F) d.a S) = 3)
    (t : Fin 18) (ht : t ∉ S) :
    finrank F (labelKernel d.a (S ∪ {t})) = 4 ∧
      subspaceSupport d.a (labelKernel d.a (S ∪ {t})) = Finset.univ \ (S ∪ {t}) ∧
      finrank F ↥(labelKernel d.a (S ∪ {t}) ⊔ fourCircuitRadical d S) = 5 ∧
      finrank F ↥(fourCircuitRadical d S ⊓ labelKernel d.a (S ∪ {t})) = 2 := by
  classical
  obtain ⟨hR,hRW,hOrth,hW⟩ := four_circuit_radical_facts d S hS hRank
  have hDis : Disjoint S {t} := Finset.disjoint_singleton_right.mpr ht
  have hK := four_circuit_extended_annihilator_finrank h12 d S {t} hS hRank hDis (by simp)
  rw [Finset.card_singleton] at hK
  have hSupp := four_circuit_extended_annihilator_support h12 d S {t} hS hRank hDis (by simp)
  set K := labelKernel d.a (S ∪ {t}) with hKdef
  obtain ⟨r,hr,hrt⟩ := four_circuit_label_nonzero_on_radical h13 h12 d S hS hRank t ht
  have hrK : r ∉ K := fun h => hrt ((mem_labelKernel _ _ _).mp h t (by simp))
  have hLt : K < K ⊔ fourCircuitRadical d S :=
    lt_of_le_of_ne le_sup_left (fun he => hrK (he ▸ Submodule.mem_sup_right hr))
  have hUp : finrank F ↥(K ⊔ fourCircuitRadical d S) ≤ 5 :=
    hW ▸ Submodule.finrank_mono (sup_le (four_circuit_labelKernel_union_le d S {t}) hRW)
  have hLow := Submodule.finrank_lt_finrank_of_lt hLt
  have hSupDim : finrank F ↥(K ⊔ fourCircuitRadical d S) = 5 := by omega
  have hSI := Submodule.finrank_sup_add_finrank_inf_eq K (fourCircuitRadical d S)
  rw [inf_comm] at hSI
  exact ⟨by omega,hSupp,hSupDim,by omega⟩

/-- Thirteen-label obstruction on the annihilator of the circuit with one further label: no
nonzero null vector of the radical lying in it activates all thirteen remaining labels. -/
theorem four_circuit_single_kernel_all_active_impossible (h13 : ZornNoThirteenLabelSingularFour F)
    (h12 : ZornSingularThreeUsesTwelve F)
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (S : Finset (Fin 18))
    (hS : S.card = 4) (hRank : finrank F (labelSpan (F := F) d.a S) = 3)
    (t : Fin 18) (ht : t ∉ S) (x : Vec 8 F) (hxR : x ∈ fourCircuitRadical d S)
    (hxt : dot (d.a t) x = 0) (hx : x ≠ 0) (hx0 : zornNorm x = 0)
    (hActive : ∀ i ∉ S, i ≠ t → dot (d.a i) x ≠ 0) : False := by
  classical
  obtain ⟨hR,hRW,hOrth,hW⟩ := four_circuit_radical_facts d S hS hRank
  obtain ⟨hK,hSupp,hSupDim,hInf⟩ := four_circuit_single_kernel_facts h13 h12 d S hS hRank t ht
  set K := labelKernel d.a (S ∪ {t}) with hKdef
  obtain ⟨p,hp,q,hq,hp0,hq0,hpq⟩ := four_circuit_exists_null_pair_of_sup hOrth hRW
    (four_circuit_labelKernel_union_le d S {t}) (by rw [hSupDim])
  have hDis : Disjoint S {t} := Finset.disjoint_singleton_right.mpr ht
  have hxK : x ∈ K := (mem_labelKernel _ _ _).mpr fun i hi => by
    rcases Finset.mem_union.mp hi with hi | hi
    · exact (mem_labelKernel _ _ _).mp (hRW hxR) i hi
    · rw [Finset.mem_singleton.mp hi]
      exact hxt
  have hCard : (Finset.univ \ (S ∪ {t})).card = 13 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,
      Finset.card_union_of_disjoint hDis,hS,Finset.card_singleton]
  have hOut (i : Fin 18) (hi : i ∉ Finset.univ \ (S ∪ {t})) :
      dot (d.a i) x = 0 ∧ dot (d.a i) p = 0 ∧ dot (d.a i) q = 0 := by
    have hi' : i ∈ S ∪ {t} := by
      simpa only [Finset.mem_sdiff,Finset.mem_univ,true_and,not_not] using hi
    exact ⟨(mem_labelKernel _ _ _).mp hxK i hi',(mem_labelKernel _ _ _).mp hp i hi',
      (mem_labelKernel _ _ _).mp hq i hi'⟩
  exact four_circuit_thirteen_label_all_active_impossible d _ hCard x p q hx hx0 hp0 hq0 hpq
    (hOrth x hxR p (four_circuit_labelKernel_union_le d S {t} hp))
    (hOrth x hxR q (four_circuit_labelKernel_union_le d S {t} hq)) hOut
    (fun i hi => by
      have hi' : i ∉ S ∧ i ≠ t := by
        simpa only [Finset.mem_sdiff,Finset.mem_univ,true_and,Finset.mem_union,
          Finset.mem_singleton,not_or] using hi
      exact hActive i hi'.1 hi'.2)

/-- Thirteen-label obstruction with one inactive label: a nonzero null vector of the radical
in the annihilator of the circuit with `t` cannot leave exactly the label `j` inactive, when `j`
vanishes on the radical plane of that annihilator and an opposing family has a nonzero
annihilator of the twelve labels other than `t` and `j`. -/
theorem four_circuit_single_kernel_one_inactive_impossible (h13 : ZornNoThirteenLabelSingularFour F)
    (h12 : ZornSingularThreeUsesTwelve F)
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (S : Finset (Fin 18))
    (hS : S.card = 4) (hRank : finrank F (labelSpan (F := F) d.a S) = 3)
    (t j : Fin 18) (ht : t ∉ S) (hj : j ∉ S) (hjt : j ≠ t)
    (x : Vec 8 F) (hxR : x ∈ fourCircuitRadical d S)
    (hxt : dot (d.a t) x = 0) (hx : x ≠ 0) (hx0 : zornNorm x = 0)
    (hjPlane : ∀ r ∈ fourCircuitRadical d S ⊓ labelKernel d.a (S ∪ {t}), dot (d.a j) r = 0)
    (hActive : ∀ i ∉ S, i ≠ t → i ≠ j → dot (d.a i) x ≠ 0)
    (hSparse : (∃ y ∈ labelKernel d.b (Finset.univ \ (S ∪ {t,j})), y ≠ 0) ∨
      (∃ z ∈ labelKernel d.c (Finset.univ \ (S ∪ {t,j})), z ≠ 0)) : False := by
  classical
  obtain ⟨hR,hRW,hOrth,hW⟩ := four_circuit_radical_facts d S hS hRank
  obtain ⟨hK,hSupp,hSupDim,hInf⟩ := four_circuit_single_kernel_facts h13 h12 d S hS hRank t ht
  set K := labelKernel d.a (S ∪ {t}) with hKdef
  have hKW := four_circuit_labelKernel_union_le d S {t}
  obtain ⟨p,hp,q,hq,hp0,hq0,hpq⟩ := four_circuit_exists_null_pair_of_sup hOrth hRW hKW
    (by rw [hSupDim])
  have hDis : Disjoint S {t} := Finset.disjoint_singleton_right.mpr ht
  have hxK : x ∈ K := (mem_labelKernel _ _ _).mpr fun i hi => by
    rcases Finset.mem_union.mp hi with hi | hi
    · exact (mem_labelKernel _ _ _).mp (hRW hxR) i hi
    · rw [Finset.mem_singleton.mp hi]
      exact hxt
  have hCard : (Finset.univ \ (S ∪ {t})).card = 13 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,
      Finset.card_union_of_disjoint hDis,hS,Finset.card_singleton]
  have hOut (i : Fin 18) (hi : i ∉ Finset.univ \ (S ∪ {t})) :
      dot (d.a i) x = 0 ∧ dot (d.a i) p = 0 ∧ dot (d.a i) q = 0 := by
    have hi' : i ∈ S ∪ {t} := by
      simpa only [Finset.mem_sdiff,Finset.mem_univ,true_and,not_not] using hi
    exact ⟨(mem_labelKernel _ _ _).mp hxK i hi',(mem_labelKernel _ _ _).mp hp i hi',
      (mem_labelKernel _ _ _).mp hq i hi'⟩
  have hjL : j ∈ Finset.univ \ (S ∪ {t}) := by simp [hj,hjt]
  have hjx : dot (d.a j) x = 0 := hjPlane x ⟨hxR,hxK⟩
  have hjpq : dot (d.a j) p ≠ 0 ∨ dot (d.a j) q ≠ 0 := by
    by_contra! hc
    have hVan := four_circuit_functional_vanishes_of_pair (P := fourCircuitRadical d S ⊓ K) hOrth
      inf_le_left (hKW hp) (hKW hq) hpq inf_le_right hp hq (by rw [hK,hInf]) (d.a j) hjPlane hc.1 hc.2
    rw [← hSupp] at hjL
    obtain ⟨v,hv,hn⟩ := (mem_subspaceSupport _ _ _).mp hjL
    exact hn (hVan v hv)
  obtain ⟨w,hwK,hwN⟩ := four_circuit_exists_nonnull_of_sup hOrth hRW hKW (by rw [hSupDim])
  have hActW : activeLabels d w ⊆ Finset.univ \ (S ∪ {t}) := by
    intro i hi
    rw [← hSupp]
    exact (mem_subspaceSupport _ _ _).mpr ⟨w,hwK,(mem_activeLabels _ _ _).mp hi⟩
  obtain ⟨hInjB,hInjC⟩ := four_circuit_nonnull_opposing_kernels_trivial d hwN _ hActW
  have hSub (i : Fin 18) (hi : i ∈ Finset.univ \ (S ∪ {t})) (hij : i ≠ j) :
      i ∈ Finset.univ \ (S ∪ {t,j}) := by
    simp only [Finset.mem_sdiff,Finset.mem_univ,true_and,Finset.mem_union,Finset.mem_insert,
      Finset.mem_singleton,not_or] at hi ⊢
    exact ⟨hi.1,hi.2,hij⟩
  have hSparse' : (∃ y : Vec 8 F, (∀ i ∈ Finset.univ \ (S ∪ {t}), i ≠ j → dot (d.b i) y = 0) ∧
        dot (d.b j) y ≠ 0) ∨
      (∃ z : Vec 8 F, (∀ i ∈ Finset.univ \ (S ∪ {t}), i ≠ j → dot (d.c i) z = 0) ∧
        dot (d.c j) z ≠ 0) := by
    rcases hSparse with ⟨y,hy,hy0⟩ | ⟨z,hz,hz0⟩
    · refine Or.inl ⟨y,fun i hi hij => (mem_labelKernel _ _ _).mp hy i (hSub i hi hij),fun hn => ?_⟩
      apply hy0
      apply hInjB y
      refine (mem_labelKernel _ _ _).mpr fun i hi => ?_
      by_cases hij : i = j
      · rw [hij]
        exact hn
      · exact (mem_labelKernel _ _ _).mp hy i (hSub i hi hij)
    · refine Or.inr ⟨z,fun i hi hij => (mem_labelKernel _ _ _).mp hz i (hSub i hi hij),fun hn => ?_⟩
      apply hz0
      apply hInjC z
      refine (mem_labelKernel _ _ _).mpr fun i hi => ?_
      by_cases hij : i = j
      · rw [hij]
        exact hn
      · exact (mem_labelKernel _ _ _).mp hz i (hSub i hi hij)
  exact four_circuit_thirteen_label_one_inactive_impossible d _ hCard x p q hx hx0 hp0 hq0 hpq
    (hOrth x hxR p (hKW hp)) (hOrth x hxR q (hKW hq)) hOut j hjL hjx hjpq
    (fun i hi hij => by
      have hi' : i ∉ S ∧ i ≠ t := by
        simpa only [Finset.mem_sdiff,Finset.mem_univ,true_and,Finset.mem_union,
          Finset.mem_singleton,not_or] using hi
      exact hActive i hi'.1 hi'.2 hij) hSparse'

end OctonionRank
