import OctonionRank.LowerBound.RegularTenFlatFrame

/-! The eight labels outside a canonical regular ten-label flat. They split into the
four labels active at `e₀` and the four active at `e₇`. Their second and output
coefficients are supported in the corresponding diagonal coordinate blocks and form
dual bases there. -/

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

theorem zorn_eq_decomposition_sum {r : ℕ} (d : Decomposition (zornTensor : Tensor 8 8 8 F) r)
    (x y : Vec 8 F) : zorn x y = ∑ t, (dot (d.a t) x * dot (d.b t) y) • d.c t := by
  rw [← eval_zornTensor, d.eval_eq]
  funext o
  simp [Finset.sum_apply]

theorem finrank_labelSpan_le_card {ι V : Type*} [AddCommGroup V] [Module F V] [DecidableEq V]
    (v : ι → V) (S : Finset ι) : finrank F (labelSpan (F := F) v S) ≤ S.card := by
  have h : labelSpan (F := F) v S = Submodule.span F ↑(S.image v) := by
    rw [labelSpan, Finset.coe_image]
  rw [h]
  exact (finrank_span_finset_le_card _).trans Finset.card_image_le

/-- Coefficients of a vanishing combination of labels of full rank vanish. -/
theorem coeff_eq_zero_of_finrank_labelSpan {ι V : Type*} [AddCommGroup V] [Module F V]
    (v : ι → V) (S : Finset ι) (h : finrank F (labelSpan (F := F) v S) = S.card)
    (c : ι → F) (hc : ∑ s ∈ S, c s • v s = 0) : ∀ s ∈ S, c s = 0 := by
  have hSet : Set.range (fun i : S => v i.1) = v '' (S : Set ι) := by
    ext w
    exact ⟨fun ⟨i, hi⟩ => ⟨i.1, i.2, hi⟩, fun ⟨i, hi, hw⟩ => ⟨⟨i, hi⟩, hw⟩⟩
  have hLin : LinearIndependent F (fun i : S => v i.1) := by
    rw [linearIndependent_iff_card_eq_finrank_span, hSet, Fintype.card_coe]
    exact h.symm
  intro s hs
  have hz := Fintype.linearIndependent_iff.mp hLin (fun i => c i.1) (by
    rw [← hc]
    exact Finset.sum_coe_sort S (fun i => c i • v i))
  exact hz ⟨s, hs⟩

theorem dot_single_right {n : ℕ} (a : Vec n F) (i : Fin n) : dot a (Pi.single i 1) = a i := by
  simp [dot, Pi.single_apply]

theorem zorn_idempotentFirst (y : Vec 8 F) (o : Fin 8) :
    zorn (Pi.single 0 1) y o = if o.val < 4 then y o else 0 := by
  fin_cases o <;> simp [zorn]

theorem zorn_idempotentLast (y : Vec 8 F) (o : Fin 8) :
    zorn (Pi.single 7 1) y o = if o.val < 4 then 0 else y o := by
  fin_cases o <;> simp [zorn]

section Canonical

variable {d : Decomposition (zornTensor : Tensor 8 8 8 F) 18} {T : Finset (Fin 18)}

/-- Labels active at the first idempotent. -/
noncomputable def regularTenFlatFirstLocal (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) :
    Finset (Fin 18) :=
  activeLabels d (Pi.single 0 1)

/-- Labels active at the second idempotent. -/
noncomputable def regularTenFlatLastLocal (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) :
    Finset (Fin 18) :=
  activeLabels d (Pi.single 7 1)

theorem mem_regularTenFlatFirstLocal (s : Fin 18) :
    s ∈ regularTenFlatFirstLocal d ↔ d.a s 0 ≠ 0 := by
  rw [regularTenFlatFirstLocal, mem_activeLabels, dot_single_right]

theorem mem_regularTenFlatLastLocal (s : Fin 18) :
    s ∈ regularTenFlatLastLocal d ↔ d.a s 7 ≠ 0 := by
  rw [regularTenFlatLastLocal, mem_activeLabels, dot_single_right]

theorem regularTenFlat_local_rank_four (x : Vec 8 F) (hx : x ≠ 0) (hn : zornNorm x = 0) :
    4 ≤ finrank F (labelSpan (F := F) d.b (activeLabels d x)) ∧
      4 ≤ finrank F (labelSpan (F := F) d.c (activeLabels d x)) := by
  have h := firstSlice_rank_le_active d x
  rw [firstSlice_zorn_rank_at_null hx hn, outputColumns_rank, inputRows_rank] at h
  exact ⟨h.2, h.1⟩

theorem regularTenFlat_local_disjoint_of_canonical [CharP F 2] (h : ZornRegularTenFlatCanonical d T) :
    Disjoint (regularTenFlatFirstLocal d) (regularTenFlatLastLocal d) := by
  classical
  rw [Finset.disjoint_left]
  intro s h0 h7
  rw [mem_regularTenFlatFirstLocal] at h0
  rw [mem_regularTenFlatLastLocal] at h7
  let l : F := -(d.a s 0 / d.a s 7)
  let x : Vec 8 F := Pi.single 0 1 + l • Pi.single 7 1
  have hl : l ≠ 0 := neg_ne_zero.mpr (div_ne_zero h0 h7)
  have hn : zornNorm x ≠ 0 := by
    have : zornNorm x = l := by simp [x, zornNorm]
    rw [this]; exact hl
  have hRank := (firstSlice_rank_le_active d x).2
  rw [firstSlice_zorn_rank_at_regular hn, inputRows_rank] at hRank
  have hSub : activeLabels d x ⊆ (Finset.univ \ T).erase s := by
    intro t ht
    rw [mem_activeLabels] at ht
    have hdot : dot (d.a t) x = d.a t 0 + l * d.a t 7 := by
      simp only [x, dot, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
      simp [Fin.sum_univ_eight]
      ring
    rw [hdot] at ht
    refine Finset.mem_erase.mpr ⟨?_, ?_⟩
    · rintro rfl
      apply ht
      simp only [l]
      field_simp
      ring
    · refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hT => ?_⟩
      obtain ⟨h0', h7'⟩ := h.2.2.2 t hT
      apply ht
      rw [h0', h7', mul_zero, add_zero]
  have hCard : ((Finset.univ \ T).erase s).card = 7 := by
    have hs : s ∈ Finset.univ \ T := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hT => ?_⟩
      exact h0 (h.2.2.2 s hT).1
    rw [Finset.card_erase_of_mem hs, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin, h.2.1]
  have hLe := (finrank_labelSpan_le_card (F := F) d.b (activeLabels d x)).trans
    (Finset.card_le_card hSub)
  omega

theorem regularTenFlat_firstLocal_subset (h : ZornRegularTenFlatCanonical d T) :
    regularTenFlatFirstLocal d ⊆ Finset.univ \ T := by
  intro s hs
  rw [mem_regularTenFlatFirstLocal] at hs
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hT => hs (h.2.2.2 s hT).1⟩

theorem regularTenFlat_lastLocal_subset (h : ZornRegularTenFlatCanonical d T) :
    regularTenFlatLastLocal d ⊆ Finset.univ \ T := by
  intro s hs
  rw [mem_regularTenFlatLastLocal] at hs
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hT => hs (h.2.2.2 s hT).2⟩

/-- Both local groups have four labels, together exhaust the complement of the flat,
and have independent second and output coefficients. -/
theorem regularTenFlat_local_cards [CharP F 2] (h : ZornRegularTenFlatCanonical d T) :
    (regularTenFlatFirstLocal d).card = 4 ∧ (regularTenFlatLastLocal d).card = 4 ∧
      regularTenFlatFirstLocal d ∪ regularTenFlatLastLocal d = Finset.univ \ T ∧
      finrank F (labelSpan (F := F) d.b (regularTenFlatFirstLocal d)) = 4 ∧
      finrank F (labelSpan (F := F) d.c (regularTenFlatFirstLocal d)) = 4 ∧
      finrank F (labelSpan (F := F) d.b (regularTenFlatLastLocal d)) = 4 ∧
      finrank F (labelSpan (F := F) d.c (regularTenFlatLastLocal d)) = 4 := by
  classical
  have h0 := regularTenFlat_local_rank_four (d := d) (Pi.single 0 1)
    (by simp [funext_iff, Pi.single_apply]) (by simp [zornNorm])
  have h7 := regularTenFlat_local_rank_four (d := d) (Pi.single 7 1)
    (by simp [funext_iff, Pi.single_apply]) (by simp [zornNorm])
  change 4 ≤ finrank F (labelSpan (F := F) d.b (regularTenFlatFirstLocal d)) ∧
    4 ≤ finrank F (labelSpan (F := F) d.c (regularTenFlatFirstLocal d)) at h0
  change 4 ≤ finrank F (labelSpan (F := F) d.b (regularTenFlatLastLocal d)) ∧
    4 ≤ finrank F (labelSpan (F := F) d.c (regularTenFlatLastLocal d)) at h7
  have hb0 := finrank_labelSpan_le_card (F := F) d.b (regularTenFlatFirstLocal d)
  have hc0 := finrank_labelSpan_le_card (F := F) d.c (regularTenFlatFirstLocal d)
  have hb7 := finrank_labelSpan_le_card (F := F) d.b (regularTenFlatLastLocal d)
  have hc7 := finrank_labelSpan_le_card (F := F) d.c (regularTenFlatLastLocal d)
  have hDis := regularTenFlat_local_disjoint_of_canonical h
  have hSub : regularTenFlatFirstLocal d ∪ regularTenFlatLastLocal d ⊆ Finset.univ \ T :=
    Finset.union_subset (regularTenFlat_firstLocal_subset h) (regularTenFlat_lastLocal_subset h)
  have hCompl : (Finset.univ \ T).card = 8 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      h.2.1]
  have hUnion := Finset.card_union_of_disjoint hDis
  have hLe := Finset.card_le_card hSub
  have hA : (regularTenFlatFirstLocal d).card = 4 := by omega
  have hB : (regularTenFlatLastLocal d).card = 4 := by omega
  refine ⟨hA, hB, Finset.eq_of_subset_of_card_le hSub (by omega), by omega, by omega,
    by omega, by omega⟩

theorem sum_eq_sum_of_vanishing {M : Type*} [AddCommMonoid M] (A : Finset (Fin 18))
    (f : Fin 18 → M) (hf : ∀ t ∉ A, f t = 0) : ∑ t, f t = ∑ t ∈ A, f t :=
  (Finset.sum_subset (Finset.subset_univ A) (fun t _ ht => hf t ht)).symm

/-- Support of the first local second and output coefficients. -/
theorem regularTenFlat_firstLocal_support [CharP F 2] (h : ZornRegularTenFlatCanonical d T)
    {s : Fin 18} (hs : s ∈ regularTenFlatFirstLocal d) (j : Fin 8) (hj : 4 ≤ j.val) :
    d.b s j = 0 ∧ d.c s j = 0 := by
  classical
  obtain ⟨hA, -, -, hbA, hcA, -, -⟩ := regularTenFlat_local_cards h
  have hOut (t : Fin 18) (ht : t ∉ regularTenFlatFirstLocal d) : d.a t 0 = 0 := by
    rw [mem_regularTenFlatFirstLocal, not_not] at ht; exact ht
  have hs0 : d.a s 0 ≠ 0 := (mem_regularTenFlatFirstLocal s).1 hs
  constructor
  · have hz : zorn (Pi.single 0 1) (Pi.single j 1 : Vec 8 F) = 0 := by
      funext o
      rw [zorn_idempotentFirst]
      split_ifs with ho
      · have : o ≠ j := by intro e; subst e; omega
        simp [Pi.single_apply, this]
      · rfl
    rw [zorn_eq_decomposition_sum d, sum_eq_sum_of_vanishing (regularTenFlatFirstLocal d) _
      (fun t ht => by rw [dot_single_right, hOut t ht, zero_mul, zero_smul])] at hz
    simp only [dot_single_right] at hz
    have := coeff_eq_zero_of_finrank_labelSpan d.c _ (hcA.trans hA.symm)
      (fun t => d.a t 0 * d.b t j) hz s hs
    exact (mul_eq_zero.mp this).resolve_left hs0
  · have hz : ∑ t ∈ regularTenFlatFirstLocal d, (d.a t 0 * d.c t j) • d.b t = 0 := by
      funext k
      have hk := congrFun (zorn_eq_decomposition_sum d (Pi.single 0 1) (Pi.single k 1)) j
      rw [zorn_idempotentFirst, if_neg (show ¬ ((j : ℕ) < 4) by omega), sum_eq_sum_of_vanishing
        (regularTenFlatFirstLocal d) _
        (fun t ht => by rw [dot_single_right, hOut t ht, zero_mul, zero_smul])] at hk
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dot_single_right] at hk ⊢
      exact (Finset.sum_congr rfl (fun t _ => by ring)).trans hk.symm
    have := coeff_eq_zero_of_finrank_labelSpan d.b _ (hbA.trans hA.symm)
      (fun t => d.a t 0 * d.c t j) hz s hs
    exact (mul_eq_zero.mp this).resolve_left hs0

/-- Support of the last local second and output coefficients. -/
theorem regularTenFlat_lastLocal_support [CharP F 2] (h : ZornRegularTenFlatCanonical d T)
    {s : Fin 18} (hs : s ∈ regularTenFlatLastLocal d) (j : Fin 8) (hj : j.val < 4) :
    d.b s j = 0 ∧ d.c s j = 0 := by
  classical
  obtain ⟨-, hA, -, -, -, hbA, hcA⟩ := regularTenFlat_local_cards h
  have hOut (t : Fin 18) (ht : t ∉ regularTenFlatLastLocal d) : d.a t 7 = 0 := by
    rw [mem_regularTenFlatLastLocal, not_not] at ht; exact ht
  have hs0 : d.a s 7 ≠ 0 := (mem_regularTenFlatLastLocal s).1 hs
  constructor
  · have hz : zorn (Pi.single 7 1) (Pi.single j 1 : Vec 8 F) = 0 := by
      funext o
      rw [zorn_idempotentLast]
      split_ifs with ho
      · rfl
      · have : o ≠ j := by intro e; subst e; omega
        simp [Pi.single_apply, this]
    rw [zorn_eq_decomposition_sum d, sum_eq_sum_of_vanishing (regularTenFlatLastLocal d) _
      (fun t ht => by rw [dot_single_right, hOut t ht, zero_mul, zero_smul])] at hz
    simp only [dot_single_right] at hz
    have := coeff_eq_zero_of_finrank_labelSpan d.c _ (hcA.trans hA.symm)
      (fun t => d.a t 7 * d.b t j) hz s hs
    exact (mul_eq_zero.mp this).resolve_left hs0
  · have hz : ∑ t ∈ regularTenFlatLastLocal d, (d.a t 7 * d.c t j) • d.b t = 0 := by
      funext k
      have hk := congrFun (zorn_eq_decomposition_sum d (Pi.single 7 1) (Pi.single k 1)) j
      rw [zorn_idempotentLast, if_pos hj, sum_eq_sum_of_vanishing
        (regularTenFlatLastLocal d) _
        (fun t ht => by rw [dot_single_right, hOut t ht, zero_mul, zero_smul])] at hk
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dot_single_right] at hk ⊢
      exact (Finset.sum_congr rfl (fun t _ => by ring)).trans hk.symm
    have := coeff_eq_zero_of_finrank_labelSpan d.b _ (hbA.trans hA.symm)
      (fun t => d.a t 7 * d.c t j) hz s hs
    exact (mul_eq_zero.mp this).resolve_left hs0

/-- Duality of the first local second and output coefficients. -/
theorem regularTenFlat_firstLocal_dual [CharP F 2] (h : ZornRegularTenFlatCanonical d T)
    {s s' : Fin 18} (hs : s ∈ regularTenFlatFirstLocal d) (hs' : s' ∈ regularTenFlatFirstLocal d) :
    d.a s 0 * dot (d.b s) (d.c s') = if s = s' then 1 else 0 := by
  classical
  obtain ⟨hA, -, -, -, hcA, -, -⟩ := regularTenFlat_local_cards h
  have hOut (t : Fin 18) (ht : t ∉ regularTenFlatFirstLocal d) : d.a t 0 = 0 := by
    rw [mem_regularTenFlatFirstLocal, not_not] at ht; exact ht
  have hc : zorn (Pi.single 0 1) (d.c s') = d.c s' := by
    funext o
    rw [zorn_idempotentFirst]
    split_ifs with ho
    · rfl
    · exact ((regularTenFlat_firstLocal_support h hs' o (by omega)).2).symm
  rw [zorn_eq_decomposition_sum d, sum_eq_sum_of_vanishing (regularTenFlatFirstLocal d) _
    (fun t ht => by rw [dot_single_right, hOut t ht, zero_mul, zero_smul])] at hc
  have hz : ∑ t ∈ regularTenFlatFirstLocal d,
      (d.a t 0 * dot (d.b t) (d.c s') - if t = s' then 1 else 0) • d.c t = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', if_pos hs', dot_single_right] at hc ⊢
    rw [hc, sub_self]
  have := coeff_eq_zero_of_finrank_labelSpan d.c _ (hcA.trans hA.symm) _ hz s hs
  exact sub_eq_zero.mp this

/-- Duality of the last local second and output coefficients. -/
theorem regularTenFlat_lastLocal_dual [CharP F 2] (h : ZornRegularTenFlatCanonical d T)
    {s s' : Fin 18} (hs : s ∈ regularTenFlatLastLocal d) (hs' : s' ∈ regularTenFlatLastLocal d) :
    d.a s 7 * dot (d.b s) (d.c s') = if s = s' then 1 else 0 := by
  classical
  obtain ⟨-, hA, -, -, -, -, hcA⟩ := regularTenFlat_local_cards h
  have hOut (t : Fin 18) (ht : t ∉ regularTenFlatLastLocal d) : d.a t 7 = 0 := by
    rw [mem_regularTenFlatLastLocal, not_not] at ht; exact ht
  have hc : zorn (Pi.single 7 1) (d.c s') = d.c s' := by
    funext o
    rw [zorn_idempotentLast]
    split_ifs with ho
    · exact ((regularTenFlat_lastLocal_support h hs' o ho).2).symm
    · rfl
  rw [zorn_eq_decomposition_sum d, sum_eq_sum_of_vanishing (regularTenFlatLastLocal d) _
    (fun t ht => by rw [dot_single_right, hOut t ht, zero_mul, zero_smul])] at hc
  have hz : ∑ t ∈ regularTenFlatLastLocal d,
      (d.a t 7 * dot (d.b t) (d.c s') - if t = s' then 1 else 0) • d.c t = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', if_pos hs', dot_single_right] at hc ⊢
    rw [hc, sub_self]
  have := coeff_eq_zero_of_finrank_labelSpan d.c _ (hcA.trans hA.symm) _ hz s hs
  exact sub_eq_zero.mp this

end Canonical

end OctonionRank
