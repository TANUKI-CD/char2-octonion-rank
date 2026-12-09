import OctonionRank.LowerBound.SixWiseFlatSmallFlats

namespace OctonionRank
namespace SixWiseFlat

open Module

variable {F : Type*} [Field F]

/-- A family for which every nonzero input uses eight labels spans on each
eleven-label subset. -/
theorem eleven_labels_span (v : Fin 18 → Vec 8 F)
    (h : ∀ x : Vec 8 F, x ≠ 0 → 8 ≤ (activeVectorLabels v x).card)
    {I : Finset (Fin 18)} (hI : 11 ≤ I.card) :
    labelSpan (F := F) v I = ⊤ := by
  classical
  by_contra htop
  have hlt := Submodule.finrank_lt htop
  have hdim := labelKernel_finrank v I
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hlt
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (p := labelKernel v I) (by
      intro hz
      rw [hz, finrank_bot] at hdim
      omega)
  have hsub : activeVectorLabels v x ⊆ Finset.univ \ I := by
    intro j hj
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
      fun hjI => (mem_activeVectorLabels _ _ _).mp hj ((mem_labelKernel _ _ _).mp hx j hjI)⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin] at hc
  have := h x hx0
  omega

variable [CharP F 2] [IsAlgClosed F]
variable (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)

/-- A short input has exactly four active labels. -/
def ZornNoShort : Prop :=
  (∀ x, x ≠ 0 → (activeLabels d x).card ≠ 4) ∧
    (∀ y, y ≠ 0 → (activeVectorLabels d.b y).card ≠ 4) ∧
    (∀ z, z ≠ 0 → (activeVectorLabels d.c z).card ≠ 4)

omit [CharP F 2] [IsAlgClosed F] in
theorem eleven_spans_of_no_short (hS : ZornSixWise d) (hN : ZornNoShort d)
    {I : Finset (Fin 18)} (hI : 11 ≤ I.card) :
    labelSpan (F := F) d.a I = ⊤ ∧ labelSpan (F := F) d.b I = ⊤ ∧
      labelSpan (F := F) d.c I = ⊤ := by
  refine ⟨eleven_labels_span _ ?_ hI, eleven_labels_span _ ?_ hI,
    eleven_labels_span _ ?_ hI⟩
  · intro x hx
    change 8 ≤ (activeLabels d x).card
    by_contra! h
    exact hN.1 x hx (zorn_sixWise_null_first_card d hS hx
      (zorn_first_null_of_card_lt d h) (by omega))
  · intro y hy
    by_contra! h
    exact hN.2.1 y hy (zorn_sixWise_null_second_card d hS hy
      (zorn_second_null_of_card_lt d h) (by omega))
  · intro z hz
    by_contra! h
    exact hN.2.2 z hz (zorn_sixWise_null_third_card d hS hz
      (zorn_third_null_of_card_lt d h) (by omega))

/-- With no short inputs, a null slice uses at least twelve labels. -/
theorem twelve_active_of_no_short (hS : ZornSixWise d) (hN : ZornNoTenFlat d)
    (hShort : ZornNoShort d) {x : Vec 8 F} (hx : x ≠ 0) (hq : zornNorm x = 0) :
    12 ≤ (activeLabels d x).card := by
  by_contra! h
  by_cases hsmall : (activeLabels d x).card ≤ 10
  · rcases zorn_null_first_card_four_or_ten d hS hN hx hq hsmall with h4 | h10
    · exact hShort.1 x hx h4
    · obtain ⟨y, hy, h4, _⟩ := (zorn_ten_active_first_opposing_shorts d hS hN hx hq h10).1
      exact hShort.2.1 y hy h4
  · obtain ⟨_, hb, hc⟩ := eleven_spans_of_no_short d hS hShort (by omega :
      11 ≤ (activeLabels d x).card)
    have hs := zorn_null_opposing_rank_sum d hx hq
    rw [hb, hc, finrank_top] at hs
    have hdim : finrank F (Vec 8 F) = 8 := by simp [Module.finrank_fintype_fun_eq_card]
    rw [hdim] at hs
    omega

end SixWiseFlat
end OctonionRank
