import OctonionRank.LowerBound.SingularSixCircuitMixedPencil
import OctonionRank.LowerBound.SingularThreeTwelveCorollaries

namespace OctonionRank

open Module
open scoped Classical

variable {F : Type*} [Field F]

theorem polarDual_ne_zero {z : Vec 8 F} (hz : z ≠ 0) : polarDualCoordinates z ≠ 0 := fun h =>
  hz ((Function.LeftInverse.injective polarDualCoordinates_involutive)
    (h.trans (polarDualCoordinatesLinear (F := F)).map_zero.symm))

/-- An output covector, read as a first input of the cycled decomposition. -/
theorem zorn_output_as_first (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (z : Vec 8 F)
    (hz : z ≠ 0) (hz0 : zornNorm z = 0) :
    ∃ (D : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (x : Vec 8 F), x ≠ 0 ∧ zornNorm x = 0 ∧
      activeLabels D x = activeVectorLabels d.c z :=
  ⟨d.toZornTrilinear.swapSecondThird.swapFirstSecond.toCoordinate,
    zornConjugate (polarDualCoordinates z),zornConjugate_ne_zero (polarDual_ne_zero hz),
    by rw [zornNorm_conjugate,zornNorm_polarDualCoordinates]; exact hz0,
    (zorn_cycle_output_to_first_supports d 0 0 z).1⟩

/-- A second input, read as a first input of the swapped decomposition. -/
theorem zorn_second_as_first (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (y : Vec 8 F)
    (hy : y ≠ 0) (hy0 : zornNorm y = 0) :
    ∃ (D : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (x : Vec 8 F), x ≠ 0 ∧ zornNorm x = 0 ∧
      activeLabels D x = activeVectorLabels d.b y :=
  ⟨d.toZornTrilinear.swapFirstSecond.toCoordinate,zornConjugate y,zornConjugate_ne_zero hy,
    by rw [zornNorm_conjugate]; exact hy0,zorn_swapFirstSecond_active d y⟩

/-- An output covector and a second input, read as a first and a second input. -/
theorem zorn_output_second_pair (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (z y : Vec 8 F)
    (hz : z ≠ 0) (hz0 : zornNorm z = 0) (hy : y ≠ 0) (hy0 : zornNorm y = 0) :
    ∃ (E : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (x' y' : Vec 8 F), x' ≠ 0 ∧ zornNorm x' = 0 ∧
      y' ≠ 0 ∧ zornNorm y' = 0 ∧ activeLabels E x' = activeVectorLabels d.c z ∧
      activeVectorLabels E.b y' = activeVectorLabels d.b y := by
  let D := d.toZornTrilinear.swapSecondThird.swapFirstSecond.toCoordinate
  refine ⟨D.toZornTrilinear.swapSecondThird.toCoordinate,
    zornConjugate (zornConjugate (polarDualCoordinates z)),
    polarDualCoordinates (polarDualCoordinates (zornConjugate y)),
    zornConjugate_ne_zero (zornConjugate_ne_zero (polarDual_ne_zero hz)),
    by rw [zornNorm_conjugate,zornNorm_conjugate,zornNorm_polarDualCoordinates]; exact hz0,
    polarDual_ne_zero (polarDual_ne_zero (zornConjugate_ne_zero hy)),
    by rw [zornNorm_polarDualCoordinates,zornNorm_polarDualCoordinates,zornNorm_conjugate]; exact hy0,
    ?_,?_⟩
  · rw [(zorn_output_coordinate_supports D (zornConjugate (polarDualCoordinates z)) 0).1]
    exact (zorn_cycle_output_to_first_supports d 0 0 z).1
  · rw [(zorn_output_coordinate_supports D 0 (polarDualCoordinates (zornConjugate y))).2]
    exact (zorn_cycle_output_to_first_supports d 0 y 0).2.2

/-- A second input and a first input, read as a first and a second input. -/
theorem zorn_second_first_pair (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (y w : Vec 8 F)
    (hy : y ≠ 0) (hy0 : zornNorm y = 0) (hw : w ≠ 0) (hw0 : zornNorm w = 0) :
    ∃ (E : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (x' y' : Vec 8 F), x' ≠ 0 ∧ zornNorm x' = 0 ∧
      y' ≠ 0 ∧ zornNorm y' = 0 ∧ activeLabels E x' = activeVectorLabels d.b y ∧
      activeVectorLabels E.b y' = activeLabels d w := by
  refine ⟨d.toZornTrilinear.swapFirstSecond.toCoordinate,zornConjugate y,zornConjugate w,
    zornConjugate_ne_zero hy,by rw [zornNorm_conjugate]; exact hy0,zornConjugate_ne_zero hw,
    by rw [zornNorm_conjugate]; exact hw0,zorn_swapFirstSecond_active d y,?_⟩
  ext i
  rw [mem_activeVectorLabels,mem_activeLabels]
  have := zorn_swap_first_second_eval_a d w i
  change _ ↔ _ at this
  exact not_congr this.symm

/-- Null activities in any mode: at least four, and neither five nor seven. -/
theorem zorn_null_activity_bounds [IsAlgClosed F] (h12 : ZornSingularThreeUsesTwelve F) (h5 : ZornNoFiveCircuit F)
    (D : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (x : Vec 8 F) (hx : x ≠ 0) (hx0 : zornNorm x = 0) :
    4 ≤ (activeLabels D x).card ∧ (activeLabels D x).card ≠ 5 ∧ (activeLabels D x).card ≠ 7 := by
  obtain ⟨_,hB,hC⟩ := zorn_five_wise_all_modes h5 D
  exact ⟨zorn_nonzero_first_active_card_lower D hx,
    zorn_null_five_active_impossible_of_five_independent D hB hC x hx hx0,
    zorn_null_seven_active_impossible h12 D x hx hx0⟩

end OctonionRank
