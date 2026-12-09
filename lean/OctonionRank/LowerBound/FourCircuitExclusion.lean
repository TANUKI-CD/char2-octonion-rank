import OctonionRank.LowerBound.FourCircuitGroupCount

/-! Exclusion of four-label circuits of first coefficients in a length-eighteen decomposition
over an algebraically closed field of characteristic two, assuming that no totally singular
four-space retains exactly thirteen labels and that every totally singular three-space retains
at least twelve labels. -/

namespace OctonionRank

open Module

variable {F : Type*} [Field F] [CharP F 2] [IsAlgClosed F]

/-- Every four first coefficient vectors of a length-eighteen decomposition are linearly
independent, given the two singular-space support statements. -/
theorem zorn_no_four_circuit (h13 : ZornNoThirteenLabelSingularFour F)
    (h12 : ZornSingularThreeUsesTwelve F) : ZornNoFourCircuit F := by
  classical
  intro d S hS
  have hLe := four_circuit_finrank_labelSpan_le_card (F := F) d.a S
  by_contra hne
  have hRank := four_circuit_rank_eq_three d S hS (by omega)
  by_cases hA : ∀ r ∈ fourCircuitRadical d S, zornNorm r = 0
  · exact four_circuit_singular_radical_impossible h13 h12 d S hS hRank hA
  · push Not at hA
    obtain ⟨R₀,hR₀R,hR₀,hR₀mem⟩ := four_circuit_null_radical d S hS hRank hA
    let C := (Finset.univ \ S).filter fun i => ∀ r ∈ R₀, dot (d.a i) r = 0
    have hC (i : Fin 18) : i ∈ C ↔ i ∉ S ∧ ∀ r ∈ R₀, dot (d.a i) r = 0 := by simp [C]
    rcases Nat.lt_or_ge C.card 3 with hSmall | hBig
    · rcases (show C.card = 0 ∨ C.card = 1 ∨ C.card = 2 by omega) with h0 | h1 | h2
      · refine four_circuit_no_central_impossible h13 h12 d S hS hRank R₀ hR₀R hR₀ hR₀mem ?_
        intro i hi
        by_contra! hc
        have hiC : i ∈ C := (hC i).mpr ⟨hi,hc⟩
        rw [Finset.card_eq_zero.mp h0] at hiC
        exact Finset.notMem_empty i hiC
      · obtain ⟨p,hp⟩ := Finset.card_eq_one.mp h1
        have hpC := (hC p).mp (hp ▸ Finset.mem_singleton_self p)
        refine four_circuit_one_central_impossible h13 h12 d S hS hRank R₀ hR₀R hR₀ hR₀mem p hpC.1
          hpC.2 ?_
        intro i hi hiC
        have : i ∈ C := (hC i).mpr ⟨hi,hiC⟩
        rw [hp] at this
        exact Finset.mem_singleton.mp this
      · obtain ⟨p,q,hpq,hpqC⟩ := Finset.card_eq_two.mp h2
        have hpC := (hC p).mp (hpqC ▸ Finset.mem_insert_self p {q})
        have hqC := (hC q).mp (hpqC ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q))
        refine four_circuit_two_central_impossible h13 h12 d S hS hRank R₀ hR₀R hR₀ hR₀mem p q hpC.1
          hqC.1 hpq hpC.2 hqC.2 ?_
        intro i hi hiC
        have : i ∈ C := (hC i).mpr ⟨hi,hiC⟩
        rw [hpqC] at this
        simpa using this
    · obtain ⟨T,hTC,hT3⟩ := Finset.exists_subset_card_eq hBig
      obtain ⟨p,q,s,hpq,hps,hqs,rfl⟩ := Finset.card_eq_three.mp hT3
      have hpC := (hC p).mp (hTC (by simp))
      have hqC := (hC q).mp (hTC (by simp))
      have hsC := (hC s).mp (hTC (by simp))
      exact four_circuit_three_central_impossible h13 h12 d S hS hRank R₀ hR₀R hR₀ p q s hpC.1 hqC.1
        hsC.1 hpq hps hqs hpC.2 hqC.2 hsC.2

end OctonionRank
