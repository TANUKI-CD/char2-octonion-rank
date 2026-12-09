import OctonionRank.LowerBound.SingularThreeTwelveRadicals
import OctonionRank.Statements.ExclusionStatements

/-! Consequences of the twelve-label bound for totally singular three-spaces: every three-space
uses at least twelve labels, any seven coefficient vectors in any mode span at least six
dimensions, and no nonzero null input in any mode has exactly seven active labels. -/

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

theorem stt_exists_le_finrank_eq_of_le {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (U : Submodule F V) {n : ℕ} (h : n ≤ finrank F U) :
    ∃ W ≤ U, finrank F W = n := by
  let b := Module.finBasis F U
  let v : Fin n → V := fun i => (b (Fin.castLE h i) : V)
  have hv : LinearIndependent F v :=
    (b.linearIndependent.comp _ (Fin.castLE_injective h)).map' U.subtype U.ker_subtype
  refine ⟨Submodule.span F (Set.range v), ?_, ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact (b (Fin.castLE h i)).2
  · rw [finrank_span_eq_card hv, Fintype.card_fin]

variable [IsAlgClosed F]

/-- Every three-dimensional input space uses at least twelve labels. -/
theorem zorn_three_space_uses_twelve (h12 : ZornSingularThreeUsesTwelve F)
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (W : Submodule F (Vec 8 F))
    (hW : finrank F W = 3) : 12 ≤ (subspaceSupport d.a W).card := by
  by_cases hS : TotallySingular W
  · exact h12 d W hW hS
  · obtain ⟨x, hx, hn⟩ : ∃ x ∈ W, zornNorm x ≠ 0 := by
      by_contra h
      push Not at h
      exact hS h
    have := zorn_nonnul_subspace_support_lower d W (by omega) x hx hn
    omega

/-- Any seven first coefficient vectors span at least six dimensions. -/
theorem zorn_seven_labels_span_six (h12 : ZornSingularThreeUsesTwelve F)
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (S : Finset (Fin 18)) (hS : S.card = 7) :
    6 ≤ finrank F (labelSpan (F := F) d.a S) := by
  by_contra hlt
  have hK := labelKernel_finrank d.a S
  obtain ⟨W, hWK, hW3⟩ := stt_exists_le_finrank_eq_of_le (labelKernel d.a S) (n := 3) (by omega)
  have h := zorn_three_space_uses_twelve h12 d W hW3
  have hsub : subspaceSupport d.a W ⊆ Finset.univ \ S :=
    (subspaceSupport_mono d.a hWK).trans (subspaceSupport_labelKernel_subset d.a S)
  have hc := Finset.card_le_card hsub
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin,
    hS] at hc
  omega

/-- The composite linear map carrying second coefficients to the first coefficients after
exchanging the two input modes. -/
noncomputable def stt_secondToFirstCoefficient : Vec 8 F →ₗ[F] Vec 8 F :=
  polarDualCoordinatesLinear.comp (zornConjugateLinear.comp polarDualCoordinatesLinear)

omit [IsAlgClosed F] in
theorem stt_secondToFirstCoefficient_injective :
    Function.Injective (stt_secondToFirstCoefficient (F := F)) := by
  intro x y h
  have h' : polarDualCoordinates (zornConjugate (polarDualCoordinates x)) =
      polarDualCoordinates (zornConjugate (polarDualCoordinates y)) := h
  have := congrArg (fun v => polarDualCoordinates (zornConjugate (polarDualCoordinates v))) h'
  simpa only [polarDualCoordinates_involutive, zornConjugate_involutive] using this

/-- Any seven second coefficient vectors span at least six dimensions. -/
theorem zorn_seven_labels_span_six_second (h12 : ZornSingularThreeUsesTwelve F)
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (S : Finset (Fin 18)) (hS : S.card = 7) :
    6 ≤ finrank F (labelSpan (F := F) d.b S) := by
  have h := zorn_seven_labels_span_six h12 d.toZornTrilinear.swapFirstSecond.toCoordinate S hS
  have he : finrank F (labelSpan (F := F) (d.toZornTrilinear.swapFirstSecond.toCoordinate).a S) =
      finrank F (labelSpan (F := F) d.b S) :=
    finrank_labelSpan_unchanged_of_injective d.b S stt_secondToFirstCoefficient
      stt_secondToFirstCoefficient_injective
  omega

/-- The composite linear map carrying output coefficients to the first coefficients after a
cyclic change of modes. -/
noncomputable def stt_outputToFirstCoefficient : Vec 8 F →ₗ[F] Vec 8 F :=
  polarDualCoordinatesLinear.comp zornConjugateLinear

omit [IsAlgClosed F] in
theorem stt_outputToFirstCoefficient_injective :
    Function.Injective (stt_outputToFirstCoefficient (F := F)) := by
  intro x y h
  have h' : polarDualCoordinates (zornConjugate x) = polarDualCoordinates (zornConjugate y) := h
  have := congrArg (fun v => zornConjugate (polarDualCoordinates v)) h'
  simpa only [polarDualCoordinates_involutive, zornConjugate_involutive] using this

/-- Any seven output coefficient vectors span at least six dimensions. -/
theorem zorn_seven_labels_span_six_output (h12 : ZornSingularThreeUsesTwelve F)
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (S : Finset (Fin 18)) (hS : S.card = 7) :
    6 ≤ finrank F (labelSpan (F := F) d.c S) := by
  have h := zorn_seven_labels_span_six h12
    d.toZornTrilinear.swapSecondThird.swapFirstSecond.toCoordinate S hS
  have he : finrank F (labelSpan (F := F)
      (d.toZornTrilinear.swapSecondThird.swapFirstSecond.toCoordinate).a S) =
      finrank F (labelSpan (F := F) d.c S) :=
    finrank_labelSpan_unchanged_of_injective d.c S stt_outputToFirstCoefficient
      stt_outputToFirstCoefficient_injective
  omega

/-- No nonzero null first input has exactly seven active labels. -/
theorem zorn_null_seven_active_impossible (h12 : ZornSingularThreeUsesTwelve F)
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (x : Vec 8 F) (hx : x ≠ 0)
    (hxq : zornNorm x = 0) : (activeLabels d x).card ≠ 7 := by
  intro h
  let S := activeLabels d x
  have hB := zorn_seven_labels_span_six_second h12 d S h
  have hC := zorn_seven_labels_span_six_output h12 d S h
  have hRank := firstSlice_active_rank_lower d x
  change (outputColumns d S).rank + (inputRows d S).rank ≤ (firstSlice zornTensor x).rank + S.card
    at hRank
  rw [firstSlice_zorn_rank_at_null hx hxq, outputColumns_rank, inputRows_rank, h] at hRank
  omega

end OctonionRank
