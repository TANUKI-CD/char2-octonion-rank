import OctonionRank.LowerBound.SubspaceSupport

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

theorem zorn_three_subspace_support_lower [CharP F 2] [IsAlgClosed F] {r : ℕ}
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) r)
    (W : Submodule F (Vec 8 F)) (hd : 3 ≤ finrank F W) :
    11 ≤ (subspaceSupport d.a W).card := by
  by_cases hW : TotallySingular W
  · have hMax := totallySingular_finrank_le_four hW
    by_cases he : finrank F W = 3
    · exact zorn_singular_three_subspace_support_lower d W he hW
    · exact (by decide : 11 ≤ 13).trans
        (zorn_singular_four_subspace_support_lower d W (by omega) hW)
  · rw [TotallySingular] at hW
    push Not at hW
    obtain ⟨x, hx, hn⟩ := hW
    exact (by omega : 11 ≤ finrank F W + 9).trans (zorn_nonnul_subspace_support_lower d W hd x hx hn)

theorem zorn_first_eight_label_rank [CharP F 2] [IsAlgClosed F]
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (S : Finset (Fin 18)) (hS : 8 ≤ S.card) :
    6 ≤ finrank F (labelSpan (F := F) d.a S) := by
  by_contra! hR
  have hDim := labelKernel_finrank d.a S
  have hSupp := zorn_three_subspace_support_lower d (labelKernel d.a S) (by omega)
  have hCard := Finset.card_le_card (subspaceSupport_labelKernel_subset d.a S)
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin] at hCard
  omega

def polarDualCoordinatesLinear : Vec 8 F →ₗ[F] Vec 8 F where
  toFun := polarDualCoordinates
  map_add' x y := by funext i; fin_cases i <;> simp [polarDualCoordinates, add_comm]
  map_smul' s x := by funext i; fin_cases i <;> simp [polarDualCoordinates]

theorem finrank_labelSpan_unchanged_of_injective {ι : Type*} (v : ι → Vec 8 F) (S : Finset ι)
    (L : Vec 8 F →ₗ[F] Vec 8 F) (hL : Function.Injective L) :
    finrank F (labelSpan (F := F) (fun i => L (v i)) S) = finrank F (labelSpan (F := F) v S) := by
  have hMap : (labelSpan (F := F) v S).map L = labelSpan (F := F) (fun i => L (v i)) S := by
    rw [labelSpan, Submodule.map_span, Set.image_image]
    rfl
  rw [← hMap]
  exact (Submodule.equivMapOfInjective L hL _).finrank_eq.symm

theorem zorn_opposing_eight_label_ranks [CharP F 2] [IsAlgClosed F]
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (S : Finset (Fin 18)) (hS : 8 ≤ S.card) :
    6 ≤ finrank F (labelSpan (F := F) d.b S) ∧ 6 ≤ finrank F (labelSpan (F := F) d.c S) := by
  let L : Vec 8 F →ₗ[F] Vec 8 F := polarDualCoordinatesLinear.comp zornConjugateLinear
  have hL : Function.Injective L :=
    (Function.LeftInverse.injective polarDualCoordinates_involutive).comp
      (Function.LeftInverse.injective zornConjugate_involutive)
  have hb := zorn_first_eight_label_rank d.toZornTrilinear.swapFirstSecond.toCoordinate S hS
  have hc := zorn_first_eight_label_rank
    d.toZornTrilinear.swapSecondThird.swapFirstSecond.toCoordinate S hS
  change 6 ≤ finrank F (labelSpan (F := F) (fun i => L (polarDualCoordinates (d.b i))) S) at hb
  change 6 ≤ finrank F (labelSpan (F := F) (fun i => L (d.c i)) S) at hc
  rw [finrank_labelSpan_unchanged_of_injective _ _ L hL] at hb
  change 6 ≤ finrank F (labelSpan (F := F) (fun i => polarDualCoordinatesLinear (d.b i)) S) at hb
  rw [finrank_labelSpan_unchanged_of_injective _ _ polarDualCoordinatesLinear
      (Function.LeftInverse.injective polarDualCoordinates_involutive)] at hb
  rw [finrank_labelSpan_unchanged_of_injective _ _ L hL] at hc
  exact ⟨hb, hc⟩

theorem zorn_null_eight_label_exact_ranks [CharP F 2] [IsAlgClosed F]
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (x : Vec 8 F) (hx : x ≠ 0) (hq : zornNorm x = 0)
    (hS : (activeLabels d x).card = 8) :
    (inputRows d (activeLabels d x)).rank = 6 ∧ (outputColumns d (activeLabels d x)).rank = 6 := by
  obtain ⟨hb, hc⟩ := zorn_opposing_eight_label_ranks d (activeLabels d x) (by omega)
  rw [← inputRows_rank] at hb
  rw [← outputColumns_rank] at hc
  have hSlice := firstSlice_active_rank_lower d x
  rw [firstSlice_zorn_rank_at_null hx hq, hS] at hSlice
  omega

theorem zorn_swapFirstSecond_active {r : ℕ}
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) r) (y : Vec 8 F) :
    activeLabels d.toZornTrilinear.swapFirstSecond.toCoordinate (zornConjugate y) =
      activeVectorLabels d.b y := by
  ext j
  rw [mem_activeLabels, mem_activeVectorLabels]
  change dot (polarDualCoordinates (zornConjugate (polarDualCoordinates (d.b j))))
    (zornConjugate y) ≠ 0 ↔ dot (d.b j) y ≠ 0
  rw [← zornPolar_eq_dot_polarDual, zornPolar_conjugate, ← dot_polarDualCoordinates]

theorem zornConjugate_ne_zero {y : Vec 8 F} (hy : y ≠ 0) : zornConjugate y ≠ 0 := by
  intro h
  apply hy
  apply Function.LeftInverse.injective zornConjugate_involutive
  rw [h]
  exact (map_zero (zornConjugateLinear (F := F))).symm

theorem zorn_second_null_active_rank_le {r : ℕ}
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) r) {y : Vec 8 F}
    (hy : y ≠ 0) (hyq : zornNorm y = 0) :
    finrank F (labelSpan (F := F) d.a (activeVectorLabels d.b y)) +
      finrank F (labelSpan (F := F) d.c (activeVectorLabels d.b y)) ≤
        4 + (activeVectorLabels d.b y).card := by
  let e := d.toZornTrilinear.swapFirstSecond.toCoordinate
  let L : Vec 8 F →ₗ[F] Vec 8 F := polarDualCoordinatesLinear.comp zornConjugateLinear
  have hL : Function.Injective L :=
    (Function.LeftInverse.injective polarDualCoordinates_involutive).comp
      (Function.LeftInverse.injective zornConjugate_involutive)
  have hLabels : activeLabels e (zornConjugate y) = activeVectorLabels d.b y :=
    zorn_swapFirstSecond_active d y
  have hyn := zornConjugate_ne_zero hy
  have hSlice := firstSlice_active_rank_lower e (zornConjugate y)
  rw [inputRows_rank, outputColumns_rank,
    firstSlice_zorn_rank_at_null hyn (by rwa [zornNorm_conjugate]), hLabels] at hSlice
  let S := activeVectorLabels d.b y
  change finrank F (labelSpan (F := F) (fun i => zornConjugateLinear (d.c i)) S) +
    finrank F (labelSpan (F := F) (fun i => L (polarDualCoordinates (d.a i))) S) ≤
      4 + S.card at hSlice
  rw [finrank_labelSpan_unchanged_of_injective _ _ zornConjugateLinear
      (Function.LeftInverse.injective zornConjugate_involutive),
    finrank_labelSpan_unchanged_of_injective _ _ L hL] at hSlice
  change finrank F (labelSpan (F := F) d.c S) +
    finrank F (labelSpan (F := F) (fun i => polarDualCoordinatesLinear (d.a i)) S) ≤
      4 + S.card at hSlice
  rw [finrank_labelSpan_unchanged_of_injective _ _ polarDualCoordinatesLinear
      (Function.LeftInverse.injective polarDualCoordinates_involutive), add_comm] at hSlice
  exact hSlice

theorem zorn_second_null_eight_label_exact_ranks [CharP F 2] [IsAlgClosed F]
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    {y : Vec 8 F} (hy : y ≠ 0) (hyq : zornNorm y = 0)
    (hS : (activeVectorLabels d.b y).card = 8) :
    finrank F (labelSpan (F := F) d.a (activeVectorLabels d.b y)) = 6 ∧
      finrank F (labelSpan (F := F) d.c (activeVectorLabels d.b y)) = 6 := by
  have ha := zorn_first_eight_label_rank d (activeVectorLabels d.b y) hS.ge
  have hc := (zorn_opposing_eight_label_ranks d (activeVectorLabels d.b y) hS.ge).2
  have h := zorn_second_null_active_rank_le d hy hyq
  omega

end OctonionRank
