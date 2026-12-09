import OctonionRank.LowerBound.SingularSixCircuitPoleBound

/-! Elementary properties of the groups of proportional nonzero linear forms: membership is
proportionality to the representative, groups of members coincide, distinct groups are disjoint,
and the group sizes add up to the number of forms. -/

set_option linter.unusedSectionVars false

namespace OctonionRank

open Module

variable {F : Type*} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι]

section Groups

variable (α : ι → Vec 3 F →ₗ[F] F)

theorem mem_formGroup_iff (i j : ι) : j ∈ formGroup α i ↔ ∃ s : F, α j = s • α i := by
  classical
  simp [formGroup]

theorem self_mem_formGroup (i : ι) : i ∈ formGroup α i :=
  (mem_formGroup_iff α i i).mpr ⟨1, by simp⟩

variable {α}

theorem formGroup_eq_of_mem (hα : ∀ i, α i ≠ 0) {i j : ι} (hj : j ∈ formGroup α i) :
    formGroup α j = formGroup α i := by
  obtain ⟨s, hs⟩ := (mem_formGroup_iff α i j).mp hj
  have hs0 : s ≠ 0 := by
    rintro rfl; exact hα j (by rw [hs, zero_smul])
  ext k
  rw [mem_formGroup_iff, mem_formGroup_iff]
  constructor
  · rintro ⟨t, ht⟩; exact ⟨t * s, by rw [ht, hs, smul_smul]⟩
  · rintro ⟨t, ht⟩
    refine ⟨t * s⁻¹, ?_⟩
    rw [ht, show α i = s⁻¹ • α j by rw [hs, smul_smul, inv_mul_cancel₀ hs0, one_smul], smul_smul]

theorem exists_rep_of_mem_formGroups {J : Finset ι} (hJ : J ∈ formGroups α) :
    ∃ i, J = formGroup α i := by
  classical
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hJ
  exact ⟨i, rfl⟩

theorem formGroup_mem_formGroups (i : ι) : formGroup α i ∈ formGroups α := by
  classical
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

theorem mem_group_iff (hα : ∀ i, α i ≠ 0) {J : Finset ι} (hJ : J ∈ formGroups α) (i : ι) :
    i ∈ J ↔ formGroup α i = J := by
  obtain ⟨j, rfl⟩ := exists_rep_of_mem_formGroups hJ
  constructor
  · exact formGroup_eq_of_mem hα
  · intro h; rw [← h]; exact self_mem_formGroup α i

theorem formGroups_disjoint (hα : ∀ i, α i ≠ 0) {J K : Finset ι} (hJ : J ∈ formGroups α)
    (hK : K ∈ formGroups α) (hJK : J ≠ K) : Disjoint J K := by
  rw [Finset.disjoint_left]
  intro i hiJ hiK
  exact hJK (((mem_group_iff hα hJ i).mp hiJ).symm.trans ((mem_group_iff hα hK i).mp hiK))

theorem sum_card_formGroups (hα : ∀ i, α i ≠ 0) :
    ∑ J ∈ formGroups α, J.card = Fintype.card ι := by
  classical
  have hU : (formGroups α).biUnion id = Finset.univ := by
    ext i
    simp only [Finset.mem_biUnion, id, Finset.mem_univ, iff_true]
    exact ⟨formGroup α i, formGroup_mem_formGroups i, self_mem_formGroup α i⟩
  rw [← Finset.card_univ, ← hU, Finset.card_biUnion]
  · rfl
  · intro J hJ K hK hJK
    exact formGroups_disjoint hα hJ hK hJK

/-- Proportionality of a member's form to any member of its group, with a nonzero factor. -/
theorem proportional_of_mem_group (hα : ∀ i, α i ≠ 0) {J : Finset ι} (hJ : J ∈ formGroups α)
    {i j : ι} (hi : i ∈ J) (hj : j ∈ J) : ∃ s : F, s ≠ 0 ∧ α j = s • α i := by
  have h := (mem_group_iff hα hJ i).mp hi
  rw [← h] at hj
  obtain ⟨s, hs⟩ := (mem_formGroup_iff α i j).mp hj
  refine ⟨s, ?_, hs⟩
  rintro rfl; exact hα j (by rw [hs, zero_smul])

end Groups

/-- Sum of naturals at least two over a finite set: some term is at least two, or two distinct
terms are positive. -/
theorem sum_ge_two_cases {β : Type*} (G : Finset β) (f : β → ℕ) (h : 2 ≤ ∑ J ∈ G, f J) :
    (∃ J ∈ G, 2 ≤ f J) ∨ (∃ J ∈ G, ∃ K ∈ G, J ≠ K ∧ 1 ≤ f J ∧ 1 ≤ f K) := by
  classical
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2⟩ := hc
  by_cases hpos : ∃ J ∈ G, 1 ≤ f J
  · obtain ⟨J, hJ, hfJ⟩ := hpos
    have : ∑ K ∈ G, f K = f J := by
      apply Finset.sum_eq_single J
      · intro K hK hKJ
        by_contra hne
        exact absurd (h2 K hK J hJ hKJ (by omega)) (by omega)
      · intro hJn; exact absurd hJ hJn
    have := h1 J hJ
    omega
  · push Not at hpos
    have : ∑ K ∈ G, f K = 0 := Finset.sum_eq_zero (fun K hK => by have := hpos K hK; omega)
    omega

end OctonionRank
