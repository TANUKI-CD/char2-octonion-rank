import OctonionRank.LowerBound.NullActivity
import OctonionRank.LowerBound.EightLabelPencils

namespace OctonionRank

open Module

variable {F : Type*} [Field F] {r : ℕ}

structure ZornFiveIndependentNoSingularSix (v : Fin r → Vec 8 F) : Prop where
  five : ∀ S : Finset (Fin r), S.card = 5 → finrank F (labelSpan (F := F) v S) = 5
  noSingularSix : ∀ S : Finset (Fin r), ZornSixLabelCircuit v S → ¬ TotallySingular (labelKernel v S)

theorem zorn_circuit_conditions_transport
    (u v : Fin r → Vec 8 F) (e : Vec 8 F ≃ₗ[F] Vec 8 F)
    (hEval : ∀ x i, dot (u i) x = 0 ↔ dot (v i) (e x) = 0)
    (hNorm : ∀ x, zornNorm (e x) = zornNorm x) (h : ZornFiveIndependentNoSingularSix u) :
    ZornFiveIndependentNoSingularSix v := by
  have hK (S : Finset (Fin r)) : (labelKernel u S).map e.toLinearMap = labelKernel v S := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact (mem_labelKernel v S _).mpr (fun i hi => (hEval x i).mp ((mem_labelKernel u S _).mp hx i hi))
    · intro hy
      refine ⟨e.symm y,(mem_labelKernel u S _).mpr (fun i hi => (hEval _ _).mpr ?_),e.apply_symm_apply y⟩
      rw [e.apply_symm_apply]
      exact (mem_labelKernel v S _).mp hy i hi
  have hR (S : Finset (Fin r)) : finrank F (labelSpan (F := F) v S) = finrank F (labelSpan (F := F) u S) := by
    have hu := labelKernel_finrank u S
    have hv := labelKernel_finrank v S
    rw [← hK,LinearEquiv.finrank_map_eq] at hv
    omega
  refine ⟨fun S hS => (hR S).trans (h.five S hS),fun S hCir hSing => ?_⟩
  apply h.noSingularSix S ⟨hCir.1,(hR S).symm.trans hCir.2.1,
    fun i hi => (hR (S.erase i)).symm.trans (hCir.2.2 i hi)⟩
  intro x hx
  have hImg : e x ∈ labelKernel v S := by
    rw [← hK]
    exact ⟨x,hx,rfl⟩
  exact (hNorm x).symm.trans (hSing (e x) hImg)

def zornOutputCycleInputEquiv : Vec 8 F ≃ₗ[F] Vec 8 F :=
  (LinearEquiv.ofInvolutive polarDualCoordinatesLinear polarDualCoordinates_involutive).trans
    (LinearEquiv.ofInvolutive zornConjugateLinear zornConjugate_involutive)

theorem zorn_output_cycle_input_equiv_norm (x : Vec 8 F) :
    zornNorm (zornOutputCycleInputEquiv x) = zornNorm x := by
  change zornNorm (zornConjugate (polarDualCoordinates x)) = _
  rw [zornNorm_conjugate,zornNorm_polarDualCoordinates]

theorem zorn_output_cycle_input_equiv_symm_norm (x : Vec 8 F) :
    zornNorm (zornOutputCycleInputEquiv.symm x) = zornNorm x := by
  change zornNorm (polarDualCoordinates (zornConjugate x)) = _
  rw [zornNorm_polarDualCoordinates,zornNorm_conjugate]

theorem zorn_output_cycle_preserves_circuit_conditions
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) r)
    (hA : ZornFiveIndependentNoSingularSix d.a) (hB : ZornFiveIndependentNoSingularSix d.b)
    (hC : ZornFiveIndependentNoSingularSix d.c) :
    let e := d.toZornTrilinear.swapSecondThird.swapFirstSecond.toCoordinate
    ZornFiveIndependentNoSingularSix e.a ∧ ZornFiveIndependentNoSingularSix e.b ∧
      ZornFiveIndependentNoSingularSix e.c := by
  dsimp only
  let D := d.toZornTrilinear.swapSecondThird.swapFirstSecond.toCoordinate
  refine ⟨zorn_circuit_conditions_transport d.c D.a zornOutputCycleInputEquiv ?_
    zorn_output_cycle_input_equiv_norm hC,
    zorn_circuit_conditions_transport d.a D.b (LinearEquiv.refl F _) ?_ (fun _ => rfl) hA,
    zorn_circuit_conditions_transport d.b D.c zornOutputCycleInputEquiv.symm ?_
      zorn_output_cycle_input_equiv_symm_norm hB⟩
  · intro x i
    have h := Finset.ext_iff.mp (zorn_cycle_output_to_first_supports d 0 0 x).1 i
    rw [mem_activeLabels,mem_activeVectorLabels] at h
    change dot (d.c i) x = 0 ↔ dot (D.a i) (zornConjugate (polarDualCoordinates x)) = 0
    simpa only [not_ne_iff] using not_congr h.symm
  · intro x i
    have h := Finset.ext_iff.mp (zorn_cycle_output_to_first_supports d x 0 0).2.1 i
    rw [mem_activeVectorLabels,mem_activeLabels] at h
    simpa only [LinearEquiv.refl_apply,not_ne_iff] using not_congr h.symm
  · intro x i
    have h := Finset.ext_iff.mp (zorn_cycle_output_to_first_supports d 0 x 0).2.2 i
    rw [mem_activeVectorLabels,mem_activeVectorLabels] at h
    change dot (d.b i) x = 0 ↔ dot (D.c i) (polarDualCoordinates (zornConjugate x)) = 0
    simpa only [not_ne_iff] using not_congr h.symm

theorem zorn_exclude_null_activities_all_modes
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) r)
    (hA : ZornFiveIndependentNoSingularSix d.a) (hB : ZornFiveIndependentNoSingularSix d.b)
    (hC : ZornFiveIndependentNoSingularSix d.c) :
    (∀ x : Vec 8 F, x ≠ 0 → zornNorm x = 0 →
      (activeLabels d x).card ≠ 5 ∧ (activeLabels d x).card ≠ 6 ∧ (activeLabels d x).card ≠ 7) ∧
    (∀ x : Vec 8 F, x ≠ 0 → zornNorm x = 0 →
      (activeVectorLabels d.b x).card ≠ 5 ∧ (activeVectorLabels d.b x).card ≠ 6 ∧
      (activeVectorLabels d.b x).card ≠ 7) ∧
    (∀ x : Vec 8 F, x ≠ 0 → zornNorm x = 0 →
      (activeVectorLabels d.c x).card ≠ 5 ∧ (activeVectorLabels d.c x).card ≠ 6 ∧
      (activeVectorLabels d.c x).card ≠ 7) := by
  have hFirst (D : Decomposition (zornTensor : Tensor 8 8 8 F) r)
      (hB : ZornFiveIndependentNoSingularSix D.b) (hC : ZornFiveIndependentNoSingularSix D.c)
      (x : Vec 8 F) (hx : x ≠ 0) (hNull : zornNorm x = 0) :
      (activeLabels D x).card ≠ 5 ∧ (activeLabels D x).card ≠ 6 ∧ (activeLabels D x).card ≠ 7 :=
    ⟨zorn_null_five_active_impossible_of_five_independent D hB.five hC.five x hx hNull,
      zorn_null_six_active_impossible_of_no_singular_six_circuit D hB.five hC.five hB.noSingularSix x hx hNull,
      zorn_null_seven_active_impossible_of_no_singular_six_circuit D hB.five hC.five
        hB.noSingularSix hC.noSingularSix x hx hNull⟩
  let D := d.toZornTrilinear.swapSecondThird.swapFirstSecond.toCoordinate
  let D' := D.toZornTrilinear.swapSecondThird.swapFirstSecond.toCoordinate
  obtain ⟨hDA,hDB,hDC⟩ := zorn_output_cycle_preserves_circuit_conditions d hA hB hC
  obtain ⟨_,hD'B,hD'C⟩ := zorn_output_cycle_preserves_circuit_conditions D hDA hDB hDC
  have h0 (x : Vec 8 F) (hx : x ≠ 0) : zornOutputCycleInputEquiv x ≠ 0 := by
    intro h
    exact hx (zornOutputCycleInputEquiv.injective (h.trans (map_zero _).symm))
  refine ⟨hFirst d hB hC,?_,?_⟩
  · intro x hx hNull
    let y := zornOutputCycleInputEquiv.symm x
    have hy : y ≠ 0 := by
      intro h
      exact hx (zornOutputCycleInputEquiv.symm.injective (h.trans (map_zero _).symm))
    have hyv : zornNorm y = 0 := (zorn_output_cycle_input_equiv_symm_norm x).trans hNull
    have hY := hFirst D' hD'B hD'C (zornOutputCycleInputEquiv y) (h0 y hy)
      ((zorn_output_cycle_input_equiv_norm y).trans hyv)
    have h1 := (zorn_cycle_output_to_first_supports D 0 0 y).1
    have h2 := (zorn_cycle_output_to_first_supports d 0 x 0).2.2
    change activeLabels D' (zornOutputCycleInputEquiv y) = activeVectorLabels D.c y at h1
    change activeVectorLabels D.c y = activeVectorLabels d.b x at h2
    rwa [h1,h2] at hY
  · intro x hx hNull
    have hX := hFirst D hDB hDC (zornOutputCycleInputEquiv x) (h0 x hx)
      ((zorn_output_cycle_input_equiv_norm x).trans hNull)
    have h := (zorn_cycle_output_to_first_supports d 0 0 x).1
    change activeLabels D (zornOutputCycleInputEquiv x) = activeVectorLabels d.c x at h
    rwa [h] at hX

end OctonionRank
