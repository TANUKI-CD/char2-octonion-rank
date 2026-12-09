import OctonionRank.LowerBound.FiveCircuitBasic
import OctonionRank.LowerBound.EightLabelPencils

/-! Support bounds for subspaces of second inputs and output covectors, obtained by cycling the
trilinear modes, and the exclusion of a null first input with exactly seven active labels. -/

namespace OctonionRank

open Module

set_option linter.unusedSectionVars false

variable {F : Type*} [Field F]

/-- A decomposition whose first coefficients are the second coefficients of `d`. -/
theorem zorn_second_mode_as_first (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) :
    ∃ G : Decomposition (zornTensor : Tensor 8 8 8 F) 18, G.a = d.b := by
  let D := d.toZornTrilinear.swapSecondThird.swapFirstSecond.toCoordinate
  let G := D.toZornTrilinear.swapSecondThird.swapFirstSecond.toCoordinate
  refine ⟨G, ?_⟩
  funext i
  change polarDualCoordinates (zornConjugate (zornConjugate (polarDualCoordinates (d.b i)))) = d.b i
  rw [zornConjugate_involutive, polarDualCoordinates_involutive]

/-- Output supports become first supports after an injective coordinate change. -/
theorem zorn_third_mode_as_first (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) :
    ∃ G : Decomposition (zornTensor : Tensor 8 8 8 F) 18, ∃ L : Vec 8 F →ₗ[F] Vec 8 F,
      Function.Injective L ∧ ∀ W : Submodule F (Vec 8 F),
        subspaceSupport G.a (W.map L) = subspaceSupport d.c W := by
  let d' := d.toZornTrilinear.swapSecondThird.swapFirstSecond.toCoordinate
  let L : Vec 8 F →ₗ[F] Vec 8 F := zornConjugateLinear.comp polarDualCoordinatesLinear
  refine ⟨d', L, (Function.LeftInverse.injective zornConjugate_involutive).comp
      (Function.LeftInverse.injective polarDualCoordinates_involutive), fun W => ?_⟩
  have hActive (z : Vec 8 F) : activeLabels d' (L z) = activeVectorLabels d.c z :=
    (zorn_cycle_output_to_first_supports d 0 0 z).1
  ext i
  rw [mem_subspaceSupport, mem_subspaceSupport]
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, h⟩
    have hi := (mem_activeLabels d' (L z) i).mpr h
    rw [hActive] at hi
    exact ⟨z, hz, (mem_activeVectorLabels _ _ _).mp hi⟩
  · rintro ⟨z, hz, h⟩
    have hi := (mem_activeVectorLabels _ _ _).mpr h
    rw [← hActive] at hi
    exact ⟨L z, ⟨z, hz, rfl⟩, (mem_activeLabels _ _ _).mp hi⟩

/-- Pencil bound in the second mode. -/
theorem zorn_second_two_subspace_support_lower [Infinite F]
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (W : Submodule F (Vec 8 F)) (hd : 2 ≤ finrank F W) :
    8 ≤ (subspaceSupport d.b W).card := by
  obtain ⟨G, hG⟩ := zorn_second_mode_as_first d
  rw [← hG]
  exact zorn_two_subspace_support_lower G W hd

/-- Pencil bound in the output mode. -/
theorem zorn_third_two_subspace_support_lower [Infinite F]
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (W : Submodule F (Vec 8 F)) (hd : 2 ≤ finrank F W) :
    8 ≤ (subspaceSupport d.c W).card := by
  obtain ⟨G, L, hL, hS⟩ := zorn_third_mode_as_first d
  rw [← hS]
  apply zorn_two_subspace_support_lower G
  rw [(Submodule.equivMapOfInjective L hL W).finrank_eq.symm]
  exact hd

variable [CharP F 2] [IsAlgClosed F]

/-- Three-space bound in the second mode, using the twelve-label singular three bound. -/
theorem zorn_second_three_subspace_support_lower (h12 : ZornSingularThreeUsesTwelve F)
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (W : Submodule F (Vec 8 F)) (hd : 3 ≤ finrank F W) :
    12 ≤ (subspaceSupport d.b W).card := by
  obtain ⟨G, hG⟩ := zorn_second_mode_as_first d
  rw [← hG]
  exact four_circuit_three_space_support_lower h12 G W hd

/-- Three-space bound in the output mode. -/
theorem zorn_third_three_subspace_support_lower (h12 : ZornSingularThreeUsesTwelve F)
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (W : Submodule F (Vec 8 F)) (hd : 3 ≤ finrank F W) :
    12 ≤ (subspaceSupport d.c W).card := by
  obtain ⟨G, L, hL, hS⟩ := zorn_third_mode_as_first d
  rw [← hS]
  apply four_circuit_three_space_support_lower h12 G
  rw [(Submodule.equivMapOfInjective L hL W).finrank_eq.symm]
  exact hd

/-- Seven labels span at least six dimensions in any mode whose three-spaces need twelve labels. -/
theorem seven_labels_span_six (v : Fin 18 → Vec 8 F)
    (hThree : ∀ W : Submodule F (Vec 8 F), 3 ≤ finrank F W → 12 ≤ (subspaceSupport v W).card)
    (S : Finset (Fin 18)) (hS : 7 ≤ S.card) : 6 ≤ finrank F (labelSpan (F := F) v S) := by
  by_contra! h
  have hDim := labelKernel_finrank v S
  have hLarge := hThree (labelKernel v S) (by omega)
  have hSmall := Finset.card_le_card (subspaceSupport_labelKernel_subset v S)
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin] at hSmall
  omega

/-- A nonzero null first input cannot have exactly seven active labels. -/
theorem zorn_null_not_seven_active (h12 : ZornSingularThreeUsesTwelve F)
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (x : Vec 8 F) (hx : x ≠ 0) (hxq : zornNorm x = 0) : (activeLabels d x).card ≠ 7 := by
  intro h
  have hB := seven_labels_span_six d.b (zorn_second_three_subspace_support_lower h12 d)
    (activeLabels d x) h.ge
  have hC := seven_labels_span_six d.c (zorn_third_three_subspace_support_lower h12 d)
    (activeLabels d x) h.ge
  have hRank := firstSlice_active_rank_lower d x
  rw [firstSlice_zorn_rank_at_null hx hxq, outputColumns_rank, inputRows_rank, h] at hRank
  omega

end OctonionRank
