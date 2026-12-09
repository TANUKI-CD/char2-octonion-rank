import OctonionRank.LowerBound.FourCircuitSingularRadical

/-! The case of a four-label circuit whose radical `R` carries a nonzero norm. Its null
vectors form a plane `R₀`. A label is central if it vanishes on `R₀`. The annihilator of the
circuit with two central labels is a twelve-label totally singular three-space, which gives a
sparse opposing input. Three central labels give two sparse inputs in one opposing family
supported on eleven common labels. Two central labels contradict the thirteen-label
obstruction with one inactive label, and one central label the obstruction with all labels
active. -/

namespace OctonionRank

open Module

variable {F : Type*} [Field F] [CharP F 2] [IsAlgClosed F]

/-- The null vectors of a non-singular radical of a four-label circuit form a plane. -/
theorem four_circuit_null_radical
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (S : Finset (Fin 18))
    (hS : S.card = 4) (hRank : finrank F (labelSpan (F := F) d.a S) = 3)
    (hB : ∃ c ∈ fourCircuitRadical d S, zornNorm c ≠ 0) :
    ∃ R₀ : Submodule F (Vec 8 F), R₀ ≤ fourCircuitRadical d S ∧ finrank F R₀ = 2 ∧
      ∀ r, r ∈ R₀ ↔ r ∈ fourCircuitRadical d S ∧ zornNorm r = 0 := by
  obtain ⟨hR,hRW,hOrth,hW⟩ := four_circuit_radical_facts d S hS hRank
  obtain ⟨c,hc,hcN⟩ := hB
  exact four_circuit_null_radical_exists hOrth hR hRW hc hcN

omit [CharP F 2] in
/-- A generic point of a plane of the radical activates every label not vanishing on it. -/
theorem four_circuit_generic_plane_point
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (P : Submodule F (Vec 8 F))
    (hP : finrank F P = 2) :
    ∃ x ∈ P, x ≠ 0 ∧ ∀ i : Fin 18, (∃ r ∈ P, dot (d.a i) r ≠ 0) → dot (d.a i) x ≠ 0 := by
  obtain ⟨x,hxP,hxAct⟩ := exists_pencil_input_realizing_support d.a P hP
  refine ⟨x,hxP,?_,fun i hi => ?_⟩
  · intro hx
    have h8 := zorn_two_subspace_support_lower d P (by omega)
    rw [← hxAct,hx] at h8
    have hEmpty : activeVectorLabels d.a (0 : Vec 8 F) = ∅ := by
      ext i
      simp [mem_activeVectorLabels,dot]
    rw [hEmpty,Finset.card_empty] at h8
    omega
  · have hiSupp : i ∈ subspaceSupport d.a P := (mem_subspaceSupport _ _ _).mpr hi
    rw [← hxAct] at hiSupp
    exact (mem_activeVectorLabels _ _ _).mp hiSupp

/-- For a central label `p`, the radical plane of the annihilator of the circuit with `p` is
the null plane `R₀`. -/
theorem four_circuit_central_plane (h13 : ZornNoThirteenLabelSingularFour F)
    (h12 : ZornSingularThreeUsesTwelve F)
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (S : Finset (Fin 18))
    (hS : S.card = 4) (hRank : finrank F (labelSpan (F := F) d.a S) = 3)
    (R₀ : Submodule F (Vec 8 F)) (hR₀R : R₀ ≤ fourCircuitRadical d S) (hR₀ : finrank F R₀ = 2)
    (p : Fin 18) (hp : p ∉ S) (hpC : ∀ r ∈ R₀, dot (d.a p) r = 0) :
    fourCircuitRadical d S ⊓ labelKernel d.a (S ∪ {p}) = R₀ := by
  obtain ⟨hR,hRW,hOrth,hW⟩ := four_circuit_radical_facts d S hS hRank
  obtain ⟨-,-,-,hInf⟩ := four_circuit_single_kernel_facts h13 h12 d S hS hRank p hp
  have hLe : R₀ ≤ fourCircuitRadical d S ⊓ labelKernel d.a (S ∪ {p}) := by
    refine le_inf hR₀R fun r hr => (mem_labelKernel _ _ _).mpr fun i hi => ?_
    rcases Finset.mem_union.mp hi with hi | hi
    · exact (mem_labelKernel _ _ _).mp (hRW (hR₀R hr)) i hi
    · rw [Finset.mem_singleton.mp hi]
      exact hpC r hr
  exact (Submodule.eq_of_le_of_finrank_le hLe (by omega)).symm

/-- Two central labels give a sparse opposing input on the twelve labels outside the circuit
and the pair. -/
theorem four_circuit_central_pair_sparse_input (h12 : ZornSingularThreeUsesTwelve F)
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (S : Finset (Fin 18))
    (hS : S.card = 4) (hRank : finrank F (labelSpan (F := F) d.a S) = 3)
    (R₀ : Submodule F (Vec 8 F)) (hR₀R : R₀ ≤ fourCircuitRadical d S) (hR₀ : finrank F R₀ = 2)
    (p q : Fin 18) (hp : p ∉ S) (hq : q ∉ S) (hpq : p ≠ q)
    (hpC : ∀ r ∈ R₀, dot (d.a p) r = 0) (hqC : ∀ r ∈ R₀, dot (d.a q) r = 0) :
    (∃ y ∈ labelKernel d.b (Finset.univ \ (S ∪ {p,q})), y ≠ 0) ∨
      (∃ z ∈ labelKernel d.c (Finset.univ \ (S ∪ {p,q})), z ≠ 0) := by
  obtain ⟨hR,hRW,hOrth,hW⟩ := four_circuit_radical_facts d S hS hRank
  have hDis : Disjoint S {p,q} := by
    rw [Finset.disjoint_insert_right,Finset.disjoint_singleton_right]
    exact ⟨hp,hq⟩
  have hDim := four_circuit_extended_annihilator_finrank h12 d S {p,q} hS hRank hDis
    (by rw [Finset.card_pair hpq]; omega)
  rw [Finset.card_pair hpq] at hDim
  have hLe : R₀ ≤ labelKernel d.a (S ∪ {p,q}) ⊓ fourCircuitRadical d S := by
    refine le_inf (fun r hr => (mem_labelKernel _ _ _).mpr fun i hi => ?_) hR₀R
    rcases Finset.mem_union.mp hi with hi | hi
    · exact (mem_labelKernel _ _ _).mp (hRW (hR₀R hr)) i hi
    · rcases Finset.mem_insert.mp hi with rfl | hi
      · exact hpC r hr
      · rw [Finset.mem_singleton.mp hi]
        exact hqC r hr
  have hInfDim := Submodule.finrank_mono hLe
  have hSI := Submodule.finrank_sup_add_finrank_inf_eq (labelKernel d.a (S ∪ {p,q}))
    (fourCircuitRadical d S)
  have hPZ := four_circuit_polar_zero_of_sup_le hOrth hR (four_circuit_labelKernel_union_le d S {p,q})
    (by omega)
  exact four_circuit_pair_kernel_sparse_input h12 d S {p,q} hS hRank hDis (Finset.card_pair hpq) hPZ

omit [CharP F 2] [IsAlgClosed F] in
/-- Two sparse inputs of one opposing family attached to two pairs sharing a label `i` are
impossible: they would both annihilate eleven labels, so they would be proportional, and the
first would annihilate the thirteen labels of the annihilator of the circuit with `i`. -/
theorem four_circuit_sparse_inputs_sharing_label
    (S : Finset (Fin 18)) (hS : S.card = 4) (i j k : Fin 18) (hi : i ∉ S) (hj : j ∉ S) (hk : k ∉ S) (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (v : Fin 18 → Vec 8 F)
    (hSeven : ∀ M : Finset (Fin 18), 11 ≤ M.card → 7 ≤ finrank F (labelSpan (F := F) v M))
    (hInj : ∀ y ∈ labelKernel v (Finset.univ \ (S ∪ {i})), y = 0)
    (y₁ : Vec 8 F) (hy₁ : y₁ ∈ labelKernel v (Finset.univ \ (S ∪ {i,j}))) (hy₁N : y₁ ≠ 0)
    (y₂ : Vec 8 F) (hy₂ : y₂ ∈ labelKernel v (Finset.univ \ (S ∪ {i,k}))) (hy₂N : y₂ ≠ 0) :
    False := by
  classical
  let M := Finset.univ \ (S ∪ {i,j,k})
  have hDis : Disjoint S {i,j,k} := by
    simp only [Finset.disjoint_insert_right,Finset.disjoint_singleton_right]
    exact ⟨hi,hj,hk⟩
  have hM : M.card = 11 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,
      Finset.card_union_of_disjoint hDis,hS]
    rw [Finset.card_insert_of_notMem (by simp [hij,hik]),Finset.card_pair hjk]
  have hKer := labelKernel_finrank v M
  have hSpan := hSeven M (by omega)
  have hSub (T : Finset (Fin 18)) (hT : T ⊆ {i,j,k}) (y : Vec 8 F)
      (hy : y ∈ labelKernel v (Finset.univ \ (S ∪ T))) : y ∈ labelKernel v M :=
    (mem_labelKernel _ _ _).mpr fun l hl => (mem_labelKernel _ _ _).mp hy l (by
      simp only [M,Finset.mem_sdiff,Finset.mem_univ,true_and,Finset.mem_union,not_or] at hl ⊢
      exact ⟨hl.1,fun h => hl.2 (hT h)⟩)
  have hy₁M := hSub {i,j} (by intro l; simp; tauto) y₁ hy₁
  have hy₂M := hSub {i,k} (by intro l; simp; tauto) y₂ hy₂
  have hSpanEq : Submodule.span F {y₁} = labelKernel v M := by
    apply Submodule.eq_of_le_of_finrank_le
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hy₁M)
    · rw [finrank_span_singleton hy₁N]
      omega
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (hSpanEq ▸ hy₂M)
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hc
    exact hy₂N hc.symm
  apply hy₁N
  apply hInj
  refine (mem_labelKernel _ _ _).mpr fun l hl => ?_
  by_cases hlj : l = j
  · rw [hlj]
    have h := (mem_labelKernel _ _ _).mp hy₂ j (by simp [hj,hij.symm,hjk])
    rw [← hc] at h
    change dotLinear (v j) (c • y₁) = 0 at h
    rw [map_smul] at h
    exact (smul_eq_zero.mp h).resolve_left hc0
  · exact (mem_labelKernel _ _ _).mp hy₁ l (by
      simp only [Finset.mem_sdiff,Finset.mem_univ,true_and,Finset.mem_union,Finset.mem_insert,
        Finset.mem_singleton,not_or] at hl ⊢
      exact ⟨hl.1,hl.2,hlj⟩)

/-- On the annihilator of the circuit with a label `i`, both opposing families on the thirteen
remaining labels have trivial annihilators. -/
theorem four_circuit_single_kernel_opposing_injective (h13 : ZornNoThirteenLabelSingularFour F)
    (h12 : ZornSingularThreeUsesTwelve F)
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (S : Finset (Fin 18))
    (hS : S.card = 4) (hRank : finrank F (labelSpan (F := F) d.a S) = 3)
    (i : Fin 18) (hi : i ∉ S) :
    (∀ y ∈ labelKernel d.b (Finset.univ \ (S ∪ {i})), y = 0) ∧
      (∀ z ∈ labelKernel d.c (Finset.univ \ (S ∪ {i})), z = 0) := by
  obtain ⟨hR,hRW,hOrth,hW⟩ := four_circuit_radical_facts d S hS hRank
  obtain ⟨hK,hSupp,hSupDim,hInf⟩ := four_circuit_single_kernel_facts h13 h12 d S hS hRank i hi
  obtain ⟨w,hwK,hwN⟩ := four_circuit_exists_nonnull_of_sup hOrth hRW
    (four_circuit_labelKernel_union_le d S {i}) (by rw [hSupDim])
  have hActW : activeLabels d w ⊆ Finset.univ \ (S ∪ {i}) := by
    intro l hl
    rw [← hSupp]
    exact (mem_subspaceSupport _ _ _).mpr ⟨w,hwK,(mem_activeLabels _ _ _).mp hl⟩
  exact four_circuit_nonnull_opposing_kernels_trivial d hwN _ hActW

/-- Three central labels are impossible. -/
theorem four_circuit_three_central_impossible (h13 : ZornNoThirteenLabelSingularFour F)
    (h12 : ZornSingularThreeUsesTwelve F)
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (S : Finset (Fin 18))
    (hS : S.card = 4) (hRank : finrank F (labelSpan (F := F) d.a S) = 3)
    (R₀ : Submodule F (Vec 8 F)) (hR₀R : R₀ ≤ fourCircuitRadical d S) (hR₀ : finrank F R₀ = 2)
    (p q s : Fin 18) (hp : p ∉ S) (hq : q ∉ S) (hs : s ∉ S) (hpq : p ≠ q) (hps : p ≠ s)
    (hqs : q ≠ s) (hpC : ∀ r ∈ R₀, dot (d.a p) r = 0) (hqC : ∀ r ∈ R₀, dot (d.a q) r = 0)
    (hsC : ∀ r ∈ R₀, dot (d.a s) r = 0) : False := by
  have hSevenB (M : Finset (Fin 18)) (hM : 11 ≤ M.card) : 7 ≤ finrank F (labelSpan (F := F) d.b M) :=
    (zorn_eleven_labels_span_at_least_seven d M hM).2.1
  have hSevenC (M : Finset (Fin 18)) (hM : 11 ≤ M.card) : 7 ≤ finrank F (labelSpan (F := F) d.c M) :=
    (zorn_eleven_labels_span_at_least_seven d M hM).2.2
  have hInj (i : Fin 18) (hi : i ∉ S) := four_circuit_single_kernel_opposing_injective h13 h12 d S hS hRank i hi
  let Bp (T : Finset (Fin 18)) : Prop := ∃ y ∈ labelKernel d.b (Finset.univ \ (S ∪ T)), y ≠ 0
  let Cp (T : Finset (Fin 18)) : Prop := ∃ z ∈ labelKernel d.c (Finset.univ \ (S ∪ T)), z ≠ 0
  have hExcl (i j k : Fin 18) (hi : i ∉ S) (hj : j ∉ S) (hk : k ∉ S) (hij : i ≠ j) (hik : i ≠ k)
      (hjk : j ≠ k) : ¬ (Bp {i,j} ∧ Bp {i,k}) ∧ ¬ (Cp {i,j} ∧ Cp {i,k}) := by
    constructor
    · rintro ⟨⟨y₁,hy₁,hy₁N⟩,⟨y₂,hy₂,hy₂N⟩⟩
      exact four_circuit_sparse_inputs_sharing_label S hS i j k hi hj hk hij hik hjk
        d.b hSevenB (hInj i hi).1 y₁ hy₁ hy₁N y₂ hy₂ hy₂N
    · rintro ⟨⟨z₁,hz₁,hz₁N⟩,⟨z₂,hz₂,hz₂N⟩⟩
      exact four_circuit_sparse_inputs_sharing_label S hS i j k hi hj hk hij hik hjk
        d.c hSevenC (hInj i hi).2 z₁ hz₁ hz₁N z₂ hz₂ hz₂N
  have hPQ : Bp {p,q} ∨ Cp {p,q} :=
    four_circuit_central_pair_sparse_input h12 d S hS hRank R₀ hR₀R hR₀ p q hp hq hpq hpC hqC
  have hPS : Bp {p,s} ∨ Cp {p,s} :=
    four_circuit_central_pair_sparse_input h12 d S hS hRank R₀ hR₀R hR₀ p s hp hs hps hpC hsC
  have hQS : Bp {q,s} ∨ Cp {q,s} :=
    four_circuit_central_pair_sparse_input h12 d S hS hRank R₀ hR₀R hR₀ q s hq hs hqs hqC hsC
  have e₁ := hExcl p q s hp hq hs hpq hps hqs
  have e₂ := hExcl q p s hq hp hs hpq.symm hqs hps
  have e₃ := hExcl s p q hs hp hq hps.symm hqs.symm hpq
  rw [Finset.pair_comm q p] at e₂
  rw [Finset.pair_comm s p,Finset.pair_comm s q] at e₃
  rcases hPQ with h1 | h1 <;> rcases hPS with h2 | h2 <;> rcases hQS with h3 | h3
  · exact e₁.1 ⟨h1,h2⟩
  · exact e₁.1 ⟨h1,h2⟩
  · exact e₂.1 ⟨h1,h3⟩
  · exact e₃.2 ⟨h2,h3⟩
  · exact e₃.1 ⟨h2,h3⟩
  · exact e₂.2 ⟨h1,h3⟩
  · exact e₁.2 ⟨h1,h2⟩
  · exact e₁.2 ⟨h1,h2⟩

/-- Exactly two central labels are impossible. -/
theorem four_circuit_two_central_impossible (h13 : ZornNoThirteenLabelSingularFour F)
    (h12 : ZornSingularThreeUsesTwelve F)
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (S : Finset (Fin 18))
    (hS : S.card = 4) (hRank : finrank F (labelSpan (F := F) d.a S) = 3)
    (R₀ : Submodule F (Vec 8 F)) (hR₀R : R₀ ≤ fourCircuitRadical d S) (hR₀ : finrank F R₀ = 2)
    (hR₀mem : ∀ r, r ∈ R₀ ↔ r ∈ fourCircuitRadical d S ∧ zornNorm r = 0)
    (p q : Fin 18) (hp : p ∉ S) (hq : q ∉ S) (hpq : p ≠ q)
    (hpC : ∀ r ∈ R₀, dot (d.a p) r = 0) (hqC : ∀ r ∈ R₀, dot (d.a q) r = 0)
    (hOnly : ∀ i ∉ S, (∀ r ∈ R₀, dot (d.a i) r = 0) → i = p ∨ i = q) : False := by
  obtain ⟨x,hxP,hxN,hxAct⟩ := four_circuit_generic_plane_point d R₀ hR₀
  have hPlane := four_circuit_central_plane h13 h12 d S hS hRank R₀ hR₀R hR₀ p hp hpC
  refine four_circuit_single_kernel_one_inactive_impossible h13 h12 d S hS hRank p q hp hq hpq.symm x
    (hR₀R hxP) (hpC x hxP) hxN ((hR₀mem x).mp hxP).2 (by rw [hPlane]; exact hqC) ?_
    (four_circuit_central_pair_sparse_input h12 d S hS hRank R₀ hR₀R hR₀ p q hp hq hpq hpC hqC)
  intro i hi hip hiq
  apply hxAct
  by_contra! hc
  rcases hOnly i hi hc with h | h
  · exact hip h
  · exact hiq h

/-- Exactly one central label is impossible. -/
theorem four_circuit_one_central_impossible (h13 : ZornNoThirteenLabelSingularFour F)
    (h12 : ZornSingularThreeUsesTwelve F)
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (S : Finset (Fin 18))
    (hS : S.card = 4) (hRank : finrank F (labelSpan (F := F) d.a S) = 3)
    (R₀ : Submodule F (Vec 8 F)) (hR₀R : R₀ ≤ fourCircuitRadical d S) (hR₀ : finrank F R₀ = 2)
    (hR₀mem : ∀ r, r ∈ R₀ ↔ r ∈ fourCircuitRadical d S ∧ zornNorm r = 0)
    (p : Fin 18) (hp : p ∉ S) (hpC : ∀ r ∈ R₀, dot (d.a p) r = 0)
    (hOnly : ∀ i ∉ S, (∀ r ∈ R₀, dot (d.a i) r = 0) → i = p) : False := by
  obtain ⟨x,hxP,hxN,hxAct⟩ := four_circuit_generic_plane_point d R₀ hR₀
  refine four_circuit_single_kernel_all_active_impossible h13 h12 d S hS hRank p hp x
    (hR₀R hxP) (hpC x hxP) hxN ((hR₀mem x).mp hxP).2 ?_
  intro i hi hip
  apply hxAct
  by_contra! hc
  exact hip (hOnly i hi hc)

end OctonionRank
