import OctonionRank.LowerBound.RegularTenFlatComplementary

/-! Pairwise meeting planes in a four-dimensional space either share a common nonzero
vector or lie in a common three-dimensional subspace. -/

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

theorem finrank_vec4 : finrank F (Vec 4 F) = 4 := by
  simp [Module.finrank_fintype_fun_eq_card]

theorem exists_ne_zero_mem_of_ne_bot {W : Submodule F (Vec 4 F)} (h : W ≠ ⊥) :
    ∃ a ∈ W, a ≠ 0 := Submodule.exists_mem_ne_zero_of_ne_bot h

/-- Two distinct meeting planes meet in a line. -/
theorem planes_inf_eq_span {P Q : Submodule F (Vec 4 F)} (hP : finrank F P = 2)
    (hQ : finrank F Q = 2) (hne : P ≠ Q) {a : Vec 4 F} (ha : a ∈ (P ⊓ Q : Submodule F (Vec 4 F)))
    (ha0 : a ≠ 0) :
    P ⊓ Q = Submodule.span F {a} := by
  have hle : Submodule.span F {a} ≤ P ⊓ Q := by
    rw [Submodule.span_le, Set.singleton_subset_iff]; exact ha
  have h1 : finrank F (Submodule.span F {a}) = 1 := finrank_span_singleton ha0
  have hlt : finrank F ↥(P ⊓ Q) < 2 := by
    by_contra hge
    have hPQ := Submodule.finrank_mono (inf_le_left : P ⊓ Q ≤ P)
    have e1 : P ⊓ Q = P := Submodule.eq_of_le_of_finrank_le inf_le_left (by omega)
    have hQQ := Submodule.finrank_mono (inf_le_right : P ⊓ Q ≤ Q)
    have e2 : P ⊓ Q = Q := Submodule.eq_of_le_of_finrank_le inf_le_right (by omega)
    exact hne (e1.symm.trans e2)
  exact (Submodule.eq_of_le_of_finrank_le hle (by omega)).symm

/-- Pairwise meeting planes are concurrent or coplanar. -/
theorem planes_concurrent_or_coplanar {ι : Type*} (P : ι → Submodule F (Vec 4 F))
    (S : Finset ι) (hdim : ∀ i ∈ S, finrank F (P i) = 2)
    (hmeet : ∀ i ∈ S, ∀ j ∈ S, P i ⊓ P j ≠ ⊥) :
    (∃ a : Vec 4 F, a ≠ 0 ∧ ∀ i ∈ S, a ∈ P i) ∨
      (∃ H : Submodule F (Vec 4 F), finrank F H ≤ 3 ∧ ∀ i ∈ S, P i ≤ H) := by
  classical
  by_cases hall : ∀ i ∈ S, ∀ j ∈ S, P i = P j
  · left
    by_cases hS : S.Nonempty
    · obtain ⟨i0, hi0⟩ := hS
      have hne : P i0 ≠ ⊥ := by
        intro h; have := hdim i0 hi0; rw [h, finrank_bot] at this; omega
      obtain ⟨a, ha, ha0⟩ := exists_ne_zero_mem_of_ne_bot hne
      exact ⟨a, ha0, fun i hi => (hall i0 hi0 i hi) ▸ ha⟩
    · refine ⟨Pi.single 0 1, by simp [funext_iff, Pi.single_apply], fun i hi => ?_⟩
      exact absurd ⟨i, hi⟩ hS
  push_neg at hall
  obtain ⟨i1, hi1, i2, hi2, h12⟩ := hall
  obtain ⟨a, ha, ha0⟩ := exists_ne_zero_mem_of_ne_bot (hmeet i1 hi1 i2 hi2)
  have hL := planes_inf_eq_span (hdim i1 hi1) (hdim i2 hi2) h12 ha ha0
  let H := P i1 ⊔ P i2
  have hH : finrank F H = 3 := by
    show finrank F ↥(P i1 ⊔ P i2) = 3
    have := Submodule.finrank_sup_add_finrank_inf_eq (P i1) (P i2)
    rw [hL, finrank_span_singleton ha0, hdim i1 hi1, hdim i2 hi2] at this
    omega
  have hdich (i : ι) (hi : i ∈ S) : a ∈ P i ∨ P i ≤ H := by
    by_cases hai : a ∈ P i
    · exact Or.inl hai
    right
    obtain ⟨b1, hb1, hb10⟩ := exists_ne_zero_mem_of_ne_bot (hmeet i hi i1 hi1)
    obtain ⟨b2, hb2, hb20⟩ := exists_ne_zero_mem_of_ne_bot (hmeet i hi i2 hi2)
    by_cases hdep : ∃ c : F, b2 = c • b1
    · exfalso
      obtain ⟨c, hc⟩ := hdep
      have hc0 : c ≠ 0 := by rintro rfl; exact hb20 (by rw [hc, zero_smul])
      have hb1L : b1 ∈ (P i1 ⊓ P i2 : Submodule F (Vec 4 F)) := by
        refine ⟨hb1.2, ?_⟩
        have : b1 = c⁻¹ • b2 := by rw [hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
        rw [this]; exact (P i2).smul_mem _ hb2.2
      rw [hL] at hb1L
      obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp hb1L
      have hd0 : d ≠ 0 := by rintro rfl; exact hb10 (by rw [← hd, zero_smul])
      apply hai
      have : a = d⁻¹ • b1 := by rw [← hd, smul_smul, inv_mul_cancel₀ hd0, one_smul]
      rw [this]; exact (P i).smul_mem _ hb1.1
    · push_neg at hdep
      have hind : LinearIndependent F ![b1, b2] := by
        rw [LinearIndependent.pair_iff]
        intro s t hst
        by_cases ht : t = 0
        · subst ht
          rw [zero_smul, add_zero] at hst
          exact ⟨(smul_eq_zero.mp hst).resolve_right hb10, rfl⟩
        · exfalso
          apply hdep (-(s / t))
          have : t • b2 = -(s • b1) := eq_neg_of_add_eq_zero_right hst
          calc b2 = t⁻¹ • (t • b2) := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
            _ = -(s / t) • b1 := by rw [this, smul_neg, smul_smul, neg_smul]; ring_nf
      have hspan : Submodule.span F (Set.range ![b1, b2]) ≤ P i := by
        rw [Submodule.span_le]
        rintro _ ⟨k, rfl⟩
        fin_cases k
        · exact hb1.1
        · exact hb2.1
      have hfin : finrank F (Submodule.span F (Set.range ![b1, b2])) = 2 := by
        rw [finrank_span_eq_card hind, Fintype.card_fin]
      have heq := Submodule.eq_of_le_of_finrank_le hspan (by rw [hfin, hdim i hi])
      rw [← heq, Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      fin_cases k
      · exact Submodule.mem_sup_left hb1.2
      · exact Submodule.mem_sup_right hb2.2
  by_cases hA : ∀ i ∈ S, a ∈ P i
  · exact Or.inl ⟨a, ha0, hA⟩
  by_cases hB : ∀ i ∈ S, P i ≤ H
  · exact Or.inr ⟨H, by omega, hB⟩
  exfalso
  push_neg at hA hB
  obtain ⟨i, hi, hai⟩ := hA
  obtain ⟨j, hj, hjH⟩ := hB
  have hiH := (hdich i hi).resolve_left hai
  have haj := (hdich j hj).resolve_right hjH
  obtain ⟨b, hb, hb0⟩ := exists_ne_zero_mem_of_ne_bot (hmeet i hi j hj)
  have hjHdim : finrank F ↥(P j ⊓ H) = 1 := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (P j) H
    have hlt : H < P j ⊔ H := lt_of_le_of_ne le_sup_right (fun e => hjH (e ▸ le_sup_left))
    have h2 := Submodule.finrank_lt_finrank_of_lt hlt
    have h3 : finrank F ↥(P j ⊔ H) ≤ 4 := (Submodule.finrank_le _).trans_eq finrank_vec4
    rw [hdim j hj, hH] at h1
    omega
  have haJ : a ∈ (P j ⊓ H : Submodule F (Vec 4 F)) := ⟨haj, Submodule.mem_sup_left ha.1⟩
  have hspanA : P j ⊓ H = Submodule.span F {a} :=
    (Submodule.eq_of_le_of_finrank_le
      (by rw [Submodule.span_le, Set.singleton_subset_iff]; exact haJ)
      (by rw [hjHdim, finrank_span_singleton ha0])).symm
  have hbJ : b ∈ (P j ⊓ H : Submodule F (Vec 4 F)) := ⟨hb.2, hiH hb.1⟩
  rw [hspanA] at hbJ
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp hbJ
  have hd0 : d ≠ 0 := by rintro rfl; exact hb0 (by rw [← hd, zero_smul])
  apply hai
  have : a = d⁻¹ • b := by rw [← hd, smul_smul, inv_mul_cancel₀ hd0, one_smul]
  rw [this]; exact (P i).smul_mem _ hb.1

end OctonionRank
