import OctonionRank.LowerBound.SingularThreeTwelveGroupInputs
import OctonionRank.LowerBound.SingularThreeTwelveFormGroups

/-! Groups of proportional local first forms of an eleven-label canonical restriction: each group
has at most three labels, its two Gale losses satisfy Sylvester's bound at a generic point of its
line, and at most seven local labels vanish at any point of the plane. -/

set_option linter.unusedSectionVars false

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

/-- Rank-nullity for the image of a subspace containing the kernel. -/
theorem stt_finrank_map_add_ker {V W : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module F W] (f : V →ₗ[F] W) (N : Submodule F V) (hN : LinearMap.ker f ≤ N) :
    finrank F (N.map f) + finrank F (LinearMap.ker f) = finrank F N := by
  have h := (f.domRestrict N).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict] at h
  have hk : (LinearMap.ker (f.domRestrict N)).map N.subtype = LinearMap.ker f := by
    ext x
    simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.domRestrict_apply, Submodule.subtype_apply]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hx; exact ⟨⟨x, hN hx⟩, hx, rfl⟩
  have h2 := Submodule.finrank_map_subtype_eq N (LinearMap.ker (f.domRestrict N))
  rw [hk] at h2
  omega

section Canonical

variable (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)

/-- The labels of a set of local labels, as labels of the decomposition. -/
def sttLabels (J : Finset (canonicalLocal d)) : Finset (Fin 18) := J.map (Function.Embedding.subtype _)

theorem mem_sttLabels (J : Finset (canonicalLocal d)) (i : Fin 18) :
    i ∈ sttLabels d J ↔ ∃ h : i ∈ canonicalLocal d, (⟨i, h⟩ : canonicalLocal d) ∈ J := by
  simp [sttLabels]

theorem sttLabels_subset (J : Finset (canonicalLocal d)) : sttLabels d J ⊆ canonicalLocal d := by
  intro i hi
  obtain ⟨h, _⟩ := (mem_sttLabels d J i).mp hi
  exact h

theorem card_sttLabels (J : Finset (canonicalLocal d)) : (sttLabels d J).card = J.card := by
  simp [sttLabels]

theorem sttLabels_union (J K : Finset (canonicalLocal d)) :
    sttLabels d (J ∪ K) = sttLabels d J ∪ sttLabels d K := by
  simp [sttLabels, Finset.map_union]

theorem group_proportional {J : Finset (canonicalLocal d)} (hJ : J ∈ formGroups (localForm d)) :
    ∃ ℓ : Vec 3 F →ₗ[F] F, ℓ ≠ 0 ∧ ProportionalOn d (sttLabels d J) ℓ := by
  obtain ⟨i0, rfl⟩ := exists_rep_of_mem_formGroups hJ
  refine ⟨localForm d i0, localForm_ne_zero d i0, fun i hi hiJ => ?_⟩
  obtain ⟨h, hmem⟩ := (mem_sttLabels d _ i).mp hiJ
  exact (mem_formGroup_iff _ i0 ⟨i, hi⟩).mp hmem

theorem stt_canonical_injective :
    Function.Injective (canonicalSingularThree : Matrix (Fin 8) (Fin 3) F).mulVecLin := by
  intro x y h
  change (canonicalSingularThree : Matrix (Fin 8) (Fin 3) F).mulVec x =
    canonicalSingularThree.mulVec y at h
  rw [canonicalSingularThree_mulVec, canonicalSingularThree_mulVec] at h
  funext i
  fin_cases i
  · exact congrFun h 0
  · exact congrFun h 1
  · exact congrFun h 2

theorem stt_canonical_mem (v : Vec 3 F) :
    (canonicalSingularThree : Matrix (Fin 8) (Fin 3) F).mulVec v ∈
      (canonicalSingularThreeSpace : Submodule F (Vec 8 F)) := ⟨v, rfl⟩

/-- A group of proportional local forms has at most three labels. -/
theorem group_card_le_three [Infinite F] (h11 : (canonicalLocal d).card = 11)
    {J : Finset (canonicalLocal d)} (hJ : J ∈ formGroups (localForm d)) : J.card ≤ 3 := by
  obtain ⟨ℓ, hℓ, hprop⟩ := group_proportional d hJ
  by_contra hlt
  let S : Submodule F (Vec 8 F) :=
    (LinearMap.ker ℓ).map (canonicalSingularThree : Matrix (Fin 8) (Fin 3) F).mulVecLin
  have hS2 : 2 ≤ finrank F S := by
    have h1 := LinearMap.finrank_range_add_finrank_ker ℓ
    have h2 : finrank F (LinearMap.range ℓ) ≤ 1 := by
      have := Submodule.finrank_le (LinearMap.range ℓ); simpa using this
    have h3 : finrank F S = finrank F (LinearMap.ker ℓ) :=
      (Submodule.equivMapOfInjective _ stt_canonical_injective _).finrank_eq.symm
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h1
    omega
  apply stt_canonical_plane_killed d (by omega) (sttLabels d J) (sttLabels_subset d J)
    (by rw [card_sttLabels]; omega) S
  · rintro _ ⟨v, _, rfl⟩; exact stt_canonical_mem v
  · exact hS2
  · rintro _ ⟨v, hv, rfl⟩
    rw [mem_labelKernel]
    intro i hi
    obtain ⟨h, _⟩ := (mem_sttLabels d J i).mp hi
    obtain ⟨s, hs⟩ := hprop i h hi
    have := LinearMap.congr_fun hs v
    rw [localForm_apply] at this
    change dot (d.a i) ((canonicalSingularThree : Matrix (Fin 8) (Fin 3) F).mulVec v) = 0
    have hv' : ℓ v = 0 := LinearMap.mem_ker.mp hv
    rw [show dot (d.a i) ((canonicalSingularThree : Matrix (Fin 8) (Fin 3) F).mulVec v) =
      (s • ℓ) v from this, LinearMap.smul_apply, hv', smul_zero]

end Canonical

end OctonionRank
