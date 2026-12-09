import OctonionRank.LowerBound.SingularSixCircuitMixedLossPairs
import OctonionRank.LowerBound.SingularSixCircuitMixedEndgame
import OctonionRank.LowerBound.SingularThreeTwelveWide

/-! Groups of proportional local forms on the canonical three-space, as sets of labels: they
are pencil groups, their defects are the kernel dimensions surviving the other local labels,
and the group sizes at a point add up to the number of local labels vanishing there. -/

namespace OctonionRank

open Module
open scoped Classical

variable {F : Type*} [Field F]

/-- A nonzero linear form on the plane has two zeros with a nonzero two-by-two minor. -/
theorem exists_minorIndependent_zeros (φ : Vec 3 F →ₗ[F] F) (hφ : φ ≠ 0) :
    ∃ x₁ x₂ : Fin 3 → F, MinorIndependent x₁ x₂ ∧ φ x₁ = 0 ∧ φ x₂ = 0 := by
  have hexp : ∀ v : Vec 3 F, φ v = v 0 * φ (Pi.single 0 1) + v 1 * φ (Pi.single 1 1) +
      v 2 * φ (Pi.single 2 1) := by
    intro v
    have hv : v = v 0 • (Pi.single 0 1 : Vec 3 F) + v 1 • (Pi.single 1 1 : Vec 3 F) +
        v 2 • (Pi.single 2 1 : Vec 3 F) := by
      funext i; fin_cases i <;> simp
    conv_lhs => rw [hv]
    simp only [map_add, map_smul, smul_eq_mul]
  set a0 := φ (Pi.single 0 1)
  set a1 := φ (Pi.single 1 1)
  set a2 := φ (Pi.single 2 1)
  have hne : a0 ≠ 0 ∨ a1 ≠ 0 ∨ a2 ≠ 0 := by
    by_contra h
    push Not at h
    apply hφ
    apply LinearMap.ext
    intro v
    rw [hexp v, h.1, h.2.1, h.2.2]
    simp
  rcases hne with h | h | h
  · refine ⟨![a1, -a0, 0], ![a2, 0, -a0], Or.inr (Or.inr ?_), ?_, ?_⟩
    · simp [h]
    · rw [hexp]; simp; ring
    · rw [hexp]; simp; ring
  · refine ⟨![-a1, a0, 0], ![0, a2, -a1], Or.inr (Or.inl ?_), ?_, ?_⟩
    · simp [h]
    · rw [hexp]; simp; ring
    · rw [hexp]; simp; ring
  · refine ⟨![-a2, 0, a0], ![0, -a2, a1], Or.inl ?_, ?_, ?_⟩
    · simp [h]
    · rw [hexp]; simp; ring
    · rw [hexp]; simp; ring

section Groups

variable (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)

/-- Labels of a group of proportional local forms vanish on a common pencil. -/
theorem localLabels_isPencilGroup {J : Finset (canonicalLocal d)}
    (hJ : J ∈ formGroups (localForm d)) : IsPencilGroup d (localLabels d J) := by
  obtain ⟨i, rfl⟩ := exists_rep_of_mem_formGroups hJ
  obtain ⟨x₁, x₂, hx, h₁, h₂⟩ := exists_minorIndependent_zeros (localForm d i) (localForm_ne_zero d i)
  have hvan (x : Fin 3 → F) (hx0 : localForm d i x = 0) (t : Fin 18)
      (ht : t ∈ localLabels d (formGroup (localForm d) i)) :
      dot (d.a t) ((canonicalSingularThree : Matrix (Fin 8) (Fin 3) F).mulVec x) = 0 := by
    obtain ⟨h, hmem⟩ := (mem_localLabels d _ t).mp ht
    obtain ⟨s, hs⟩ := (mem_formGroup_iff _ i _).mp hmem
    have := LinearMap.congr_fun hs x
    rw [localForm_apply] at this
    rw [this, LinearMap.smul_apply, hx0, smul_zero]
  refine ⟨?_, x₁, x₂, hx, hvan x₁ h₁, hvan x₂ h₂⟩
  intro t ht
  obtain ⟨h, _⟩ := (mem_localLabels d _ t).mp ht
  exact h

theorem localLabels_card (J : Finset (canonicalLocal d)) : (localLabels d J).card = J.card :=
  Finset.card_map _

theorem localLabels_subset (J : Finset (canonicalLocal d)) : localLabels d J ⊆ canonicalLocal d := by
  intro t ht
  obtain ⟨h, _⟩ := (mem_localLabels d _ t).mp ht
  exact h

theorem localLabels_disjoint {J K : Finset (canonicalLocal d)} (hJ : J ∈ formGroups (localForm d))
    (hK : K ∈ formGroups (localForm d)) (hJK : J ≠ K) :
    Disjoint (localLabels d J) (localLabels d K) :=
  (Finset.disjoint_map _).mpr (formGroups_disjoint (localForm_ne_zero d) hJ hK hJK)

/-- The labels vanishing at a point are the union of the groups vanishing there. -/
theorem local_mult_add_activity (x : Vec 3 F) :
    ∑ J ∈ sttVanishingGroups (localForm d) (formGroups (localForm d)) x, J.card +
      (activeLabels d ((canonicalSingularThree : Matrix (Fin 8) (Fin 3) F).mulVec x)).card =
      (canonicalLocal d).card := by
  have hα := localForm_ne_zero d
  set V := sttVanishingGroups (localForm d) (formGroups (localForm d)) x with hV
  have hU : V.biUnion id = Finset.univ.filter (fun i => localForm d i x = 0) := by
    ext i
    simp only [Finset.mem_biUnion, id, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨J, hJ, hiJ⟩
      exact ((mem_sttVanishingGroups _ _ _ _).mp hJ).2 i hiJ
    · intro hi
      refine ⟨formGroup (localForm d) i, (mem_sttVanishingGroups _ _ _ _).mpr
        ⟨formGroup_mem_formGroups i, ?_⟩, self_mem_formGroup _ i⟩
      exact (stt_group_vanish_iff hα (formGroup_mem_formGroups i) (self_mem_formGroup _ i) x).mpr hi
  have hcard : (V.biUnion id).card = ∑ J ∈ V, J.card := by
    apply Finset.card_biUnion
    intro J hJ K hK hJK
    exact formGroups_disjoint hα ((mem_sttVanishingGroups _ _ _ _).mp hJ).1
      ((mem_sttVanishingGroups _ _ _ _).mp hK).1 hJK
  have hact : (activeLabels d ((canonicalSingularThree : Matrix (Fin 8) (Fin 3) F).mulVec x)).card =
      (Finset.univ.filter (fun i : canonicalLocal d => ¬ localForm d i x = 0)).card := by
    have he : (canonicalLocal d).filter (fun t => dot (d.a t)
        ((canonicalSingularThree : Matrix (Fin 8) (Fin 3) F).mulVec x) ≠ 0) =
        (Finset.univ.filter (fun i : canonicalLocal d => ¬ localForm d i x = 0)).map
          (Function.Embedding.subtype _) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_map, Function.Embedding.coe_subtype, localForm_apply]
      constructor
      · rintro ⟨h, hne⟩
        exact ⟨⟨t, h⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, rfl⟩
      · rintro ⟨i, hne, rfl⟩
        exact ⟨i.2, (Finset.mem_filter.mp hne).2⟩
    rw [canonical_activeLabels, he, Finset.card_map]
  have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (canonicalLocal d)))
    (fun i => localForm d i x = 0)
  rw [Finset.card_univ, Fintype.card_coe] at hsplit
  rw [← hcard, hU, hact]
  exact hsplit

end Groups

end OctonionRank
