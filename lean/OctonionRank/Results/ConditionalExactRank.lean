import OctonionRank.Statements.ExclusionStatements
import OctonionRank.LowerBound.SmallCircuitCapacity
import OctonionRank.Reductions.AlgebraicallyClosed

/-! Assembly of the rank-eighteen exclusion.

Five-wise independence and the absence of totally singular six-circuits in the first mode of
every length-eighteen decomposition give the same conditions in all three modes, through the
output cycle of the modes. The verified six-circuit theorem then gives six-wise independence in
all three modes, which `ZornSixWiseExcluded` forbids.
-/

namespace OctonionRank

open Module

variable {F : Type*} [Field F] [CharP F 2] [IsAlgClosed F]

omit [CharP F 2] [IsAlgClosed F] in
/-- The first-mode conditions for every decomposition give the conditions in all three modes. -/
theorem zorn_circuit_conditions_all_modes (h5 : ZornNoFiveCircuit F)
    (h6 : ZornNoSingularSixCircuit F) (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) :
    ZornFiveIndependentNoSingularSix d.a ∧ ZornFiveIndependentNoSingularSix d.b ∧
      ZornFiveIndependentNoSingularSix d.c := by
  have hFirst (e : Decomposition (zornTensor : Tensor 8 8 8 F) 18) :
      ZornFiveIndependentNoSingularSix e.a := ⟨h5 e, h6 e⟩
  let D := d.toZornTrilinear.swapSecondThird.swapFirstSecond.toCoordinate
  let G := D.toZornTrilinear.swapSecondThird.swapFirstSecond.toCoordinate
  have hGa : G.a = d.b := by
    funext i
    change polarDualCoordinates (zornConjugate (zornConjugate (polarDualCoordinates (d.b i)))) = d.b i
    rw [zornConjugate_involutive, polarDualCoordinates_involutive]
  refine ⟨hFirst d, hGa ▸ hFirst G, ?_⟩
  apply zorn_circuit_conditions_transport D.a d.c zornOutputCycleInputEquiv.symm _
    zorn_output_cycle_input_equiv_symm_norm (hFirst D)
  intro x i
  have h := Finset.ext_iff.mp
    (zorn_cycle_output_to_first_supports d 0 0 (zornOutputCycleInputEquiv.symm x)).1 i
  rw [mem_activeLabels, mem_activeVectorLabels] at h
  have hx : zornConjugate (polarDualCoordinates (zornOutputCycleInputEquiv.symm x)) = x :=
    zornOutputCycleInputEquiv.apply_symm_apply x
  change dot (D.a i) (zornConjugate (polarDualCoordinates (zornOutputCycleInputEquiv.symm x))) ≠ 0 ↔
    dot (d.c i) (zornOutputCycleInputEquiv.symm x) ≠ 0 at h
  rw [hx] at h
  simpa only [not_ne_iff] using not_congr h

/-- The five-circuit, singular six-circuit, and six-wise exclusions rule out length eighteen. -/
theorem zorn_no_eighteen_of_circuit_exclusions (h5 : ZornNoFiveCircuit F)
    (h6 : ZornNoSingularSixCircuit F) (hSix : ZornSixWiseExcluded F) :
    ¬ HasDecomposition (zornTensor : Tensor 8 8 8 F) 18 := by
  rintro ⟨d⟩
  obtain ⟨hA, hB, hC⟩ := zorn_circuit_conditions_all_modes h5 h6 d
  exact hSix d fun I hI =>
    zorn_all_modes_six_wise_independent_of_five_wise_and_no_singular_six d hA hB hC I hI

omit [CharP F 2] [IsAlgClosed F] in
/-- The three exclusions over the binary closure give rank nineteen over every field of
characteristic two. -/
theorem rank_eq_19_characteristicTwo_of_circuit_exclusions
    (h5 : ZornNoFiveCircuit (AlgebraicClosure (ZMod 2)))
    (h6 : ZornNoSingularSixCircuit (AlgebraicClosure (ZMod 2)))
    (hSix : ZornSixWiseExcluded (AlgebraicClosure (ZMod 2)))
    {K : Type*} [Field K] [CharP K 2] :
    tensorRank (zornTensor : Tensor 8 8 8 K) = 19 := by
  let : CharP (AlgebraicClosure (ZMod 2)) 2 :=
    charP_of_injective_ringHom (algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2))).injective 2
  exact rank_eq_19_characteristicTwo_of_no_eighteen (zorn_no_eighteen_of_circuit_exclusions h5 h6 hSix)

end OctonionRank
