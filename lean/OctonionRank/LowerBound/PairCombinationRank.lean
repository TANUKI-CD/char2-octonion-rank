import OctonionRank.LowerBound.QuarticConic

namespace OctonionRank

open Module

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [Module.Finite F V]

theorem finrank_of_submodule_and_quotient_image (U W : Submodule F V) :
    finrank F (W.map U.mkQ) + finrank F (W ⊓ U : Submodule F V) = finrank F W := by
  let f := U.mkQ.domRestrict W
  have hRange : f.range = W.map U.mkQ := LinearMap.range_domRestrict _ _
  have hKer : f.ker = (W ⊓ U).comap W.subtype := by
    ext v
    change (v : V) ∈ U.mkQ.ker ↔ (v : V) ∈ W ⊓ U
    rw [Submodule.ker_mkQ]
    exact ⟨fun h => ⟨v.2,h⟩,fun h => h.2⟩
  have hDimKer : finrank F f.ker = finrank F (W ⊓ U : Submodule F V) := by
    rw [hKer]
    exact (Submodule.comapSubtypeEquivOfLe (show W ⊓ U ≤ W from inf_le_left)).finrank_eq
  have h := f.finrank_range_add_finrank_ker
  rwa [hRange,hDimKer] at h

theorem at_most_one_combination_outside_of_span_rank_le_three
    (U : Submodule F V) (a : Fin 5 → V) (J : Finset (Fin 5))
    (hOutside : ∀ i, i ∈ J ↔ a i ∉ U)
    (hProj : LinearIndependent F (fun i : J => U.mkQ (a i.1)))
    (hNZ : ∀ i, a i ≠ 0)
    (hPair : ∀ i j : Fin 5, i ≠ j → finrank F (Submodule.span F ({a i,a j} : Set V)) = 2)
    (hFull : finrank F (Submodule.span F (Set.range a)) ≤ 3) : J.card ≤ 1 := by
  classical
  let W := Submodule.span F (Set.range a)
  let L := Finset.univ \ J
  have hW (i : Fin 5) : a i ∈ W := Submodule.subset_span ⟨i,rfl⟩
  have hL (i : Fin 5) (hi : i ∈ L) : a i ∈ U := by
    by_contra h
    exact (Finset.mem_sdiff.mp hi).2 ((hOutside i).mpr h)
  have hProjRank : J.card ≤ finrank F (W.map U.mkQ) := by
    have hRank := (linearIndependent_labelSpan_card (fun i => U.mkQ (a i)) J).mp hProj
    rw [hRank]
    apply Submodule.finrank_mono
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact ⟨a i,hW i,rfl⟩
  have hGoodRank : min 2 L.card ≤ finrank F (W ⊓ U : Submodule F V) := by
    by_cases h₂ : 2 ≤ L.card
    · obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp (by omega : 1 < L.card)
      have hSub : Submodule.span F ({a i,a j} : Set V) ≤ W ⊓ U := by
        apply Submodule.span_le.mpr
        rintro _ (rfl | he)
        · exact ⟨hW i,hL i hi⟩
        · obtain rfl := Set.mem_singleton_iff.mp he
          exact ⟨hW j,hL j hj⟩
      have h := Submodule.finrank_mono hSub
      rw [hPair i j hij] at h
      exact (Nat.min_le_left _ _).trans h
    · by_cases h₁ : 0 < L.card
      · obtain ⟨i,hi⟩ := Finset.card_pos.mp h₁
        have hSub : Submodule.span F {a i} ≤ W ⊓ U :=
          Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ⟨hW i,hL i hi⟩)
        have h := Submodule.finrank_mono hSub
        rw [finrank_span_singleton (hNZ i)] at h
        omega
      · omega
  have hRank := finrank_of_submodule_and_quotient_image U W
  have hLCard : L.card = 5 - J.card := by
    change (Finset.univ \ J).card = _
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ J),Finset.card_univ,Fintype.card_fin]
  have hJ : J.card ≤ 5 := by
    simpa using Finset.card_le_card (Finset.subset_univ J)
  change finrank F W ≤ 3 at hFull
  omega

end OctonionRank
