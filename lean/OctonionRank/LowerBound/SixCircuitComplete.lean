import OctonionRank.LowerBound.ReducibleCircuitContradiction
import OctonionRank.LowerBound.SmoothCircuitComplete

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

def zornSixCircuitSmooth (v : Fin 18 → Vec 8 F) : Prop :=
  ∀ E : Finset (Fin 18), ZornSixLabelCircuit v E →
    ∀ x ∈ labelKernel v E, x ≠ 0 → zornNorm x = 0 →
      ∃ y ∈ labelKernel v E, zornPolar x y ≠ 0

theorem zorn_circuit_smoothness_transport
    (u v : Fin 18 → Vec 8 F) (e : Vec 8 F ≃ₗ[F] Vec 8 F)
    (hEval : ∀ x i, dot (u i) x = 0 ↔ dot (v i) (e x) = 0)
    (hNorm : ∀ x, zornNorm (e x) = zornNorm x) (hSmooth : zornSixCircuitSmooth v) :
    zornSixCircuitSmooth u := by
  have hK (S : Finset (Fin 18)) : (labelKernel u S).map e.toLinearMap = labelKernel v S := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact (mem_labelKernel v S _).mpr (fun i hi => (hEval x i).mp ((mem_labelKernel u S _).mp hx i hi))
    · intro hy
      refine ⟨e.symm y,(mem_labelKernel u S _).mpr (fun i hi => (hEval _ _).mpr ?_),e.apply_symm_apply y⟩
      rw [e.apply_symm_apply]
      exact (mem_labelKernel v S _).mp hy i hi
  have hR (S : Finset (Fin 18)) :
      finrank F (labelSpan (F := F) v S) = finrank F (labelSpan (F := F) u S) := by
    have hu := labelKernel_finrank u S
    have hv := labelKernel_finrank v S
    rw [← hK,LinearEquiv.finrank_map_eq] at hv
    omega
  have hPolar (x y : Vec 8 F) : zornPolar (e x) (e y) = zornPolar x y := by
    rw [← zornNorm_polar,← zornNorm_polar,← map_add,hNorm,hNorm,hNorm]
  intro E hE x hx hx0 hxNorm
  have hEv : ZornSixLabelCircuit v E := ⟨hE.1,(hR E).trans hE.2.1,
    fun i hi => (hR (E.erase i)).trans (hE.2.2 i hi)⟩
  have hxv : e x ∈ labelKernel v E := by
    rw [← hK]
    exact ⟨x,hx,rfl⟩
  obtain ⟨y,hy,hxy⟩ := hSmooth E hEv (e x) hxv
    (fun h => hx0 (e.injective (h.trans e.map_zero.symm))) ((hNorm x).trans hxNorm)
  rw [← hK] at hy
  obtain ⟨t,ht,rfl⟩ := hy
  exact ⟨t,ht,hPolar x t ▸ hxy⟩

variable [CharP F 2] [IsAlgClosed F]

theorem zorn_six_circuits_in_first_mode_are_smooth
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (hA : ZornFiveIndependentNoSingularSix d.a) (hB : ZornFiveIndependentNoSingularSix d.b)
    (hC : ZornFiveIndependentNoSingularSix d.c) :
    zornSixCircuitSmooth d.a := by
  classical
  intro E hE x hx hx0 hxNorm
  by_contra! hn
  have hNonpolar : ∃ u ∈ labelKernel d.a E, ∃ v ∈ labelKernel d.a E, zornPolar u v ≠ 0 := by
    by_contra! h
    exact hA.noSingularSix E hE (zorn_six_circuit_polar_zero_implies_totallySingular d E hE h)
  have hW : finrank F (labelKernel d.a E) = 3 := by
    have h := labelKernel_finrank d.a E
    have hr := hE.2.1
    omega
  obtain ⟨p,q,hp,hq,hp0,hq0,hpq,hFrame,_⟩ :=
    zorn_three_with_null_radical_frame _ hW x hx hx0 hxNorm hn hNonpolar
  exact zorn_reducible_six_circuit_frame_impossible d hA hB hC E hE p q x hp hq hx hx0 hp0 hq0 hxNorm hpq
    ((zornPolar_symm p x).trans (hn p hp)) ((zornPolar_symm q x).trans (hn q hq)) hFrame

theorem zorn_six_circuits_in_all_modes_are_smooth
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (hA : ZornFiveIndependentNoSingularSix d.a) (hB : ZornFiveIndependentNoSingularSix d.b)
    (hC : ZornFiveIndependentNoSingularSix d.c) :
    zornSixCircuitSmooth d.a ∧ zornSixCircuitSmooth d.b ∧ zornSixCircuitSmooth d.c := by
  let D := d.toZornTrilinear.swapSecondThird.swapFirstSecond.toCoordinate
  let G := D.toZornTrilinear.swapSecondThird.swapFirstSecond.toCoordinate
  obtain ⟨hDA,hDB,hDC⟩ := zorn_output_cycle_preserves_circuit_conditions d hA hB hC
  obtain ⟨hGA,hGB,hGC⟩ := zorn_output_cycle_preserves_circuit_conditions D hDA hDB hDC
  have hOut (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (x : Vec 8 F) (i : Fin 18) :
      dot (d.c i) x = 0 ↔
        dot (d.toZornTrilinear.swapSecondThird.swapFirstSecond.toCoordinate.a i)
          (zornOutputCycleInputEquiv x) = 0 := by
    have h := Finset.ext_iff.mp (zorn_cycle_output_to_first_supports d 0 0 x).1 i
    rw [mem_activeLabels,mem_activeVectorLabels] at h
    change dot (d.c i) x = 0 ↔
      dot (d.toZornTrilinear.swapSecondThird.swapFirstSecond.toCoordinate.a i)
        (zornConjugate (polarDualCoordinates x)) = 0
    simpa only [not_ne_iff] using not_congr h.symm
  have hSmoothD := zorn_six_circuits_in_first_mode_are_smooth D hDA hDB hDC
  have hSmoothG := zorn_six_circuits_in_first_mode_are_smooth G hGA hGB hGC
  have hSmoothDC := zorn_circuit_smoothness_transport D.c G.a zornOutputCycleInputEquiv (hOut D)
    zorn_output_cycle_input_equiv_norm hSmoothG
  refine ⟨zorn_six_circuits_in_first_mode_are_smooth d hA hB hC,?_ ,
    zorn_circuit_smoothness_transport d.c D.a zornOutputCycleInputEquiv (hOut d)
      zorn_output_cycle_input_equiv_norm hSmoothD⟩
  apply zorn_circuit_smoothness_transport d.b D.c zornOutputCycleInputEquiv.symm
  · intro x i
    have h := Finset.ext_iff.mp (zorn_cycle_output_to_first_supports d 0 x 0).2.2 i
    rw [mem_activeVectorLabels,mem_activeVectorLabels] at h
    change dot (d.b i) x = 0 ↔ dot (D.c i) (polarDualCoordinates (zornConjugate x)) = 0
    simpa only [not_ne_iff] using not_congr h.symm
  · exact zorn_output_cycle_input_equiv_symm_norm
  · exact hSmoothDC

theorem zorn_six_wise_independent_of_five_wise_and_no_singular_six
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (hA : ZornFiveIndependentNoSingularSix d.a) (hB : ZornFiveIndependentNoSingularSix d.b)
    (hC : ZornFiveIndependentNoSingularSix d.c)
    (I : Finset (Fin 18)) (hI : I.card = 6) :
    finrank F (labelSpan (F := F) d.a I) = 6 := by
  obtain ⟨sA,sB,sC⟩ := zorn_six_circuits_in_all_modes_are_smooth d hA hB hC
  exact zorn_six_wise_independent_of_smooth_circuit_conditions d hA hB hC sA sB sC I hI

theorem zorn_all_modes_six_wise_independent_of_five_wise_and_no_singular_six
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (hA : ZornFiveIndependentNoSingularSix d.a) (hB : ZornFiveIndependentNoSingularSix d.b)
    (hC : ZornFiveIndependentNoSingularSix d.c)
    (I : Finset (Fin 18)) (hI : I.card = 6) :
    finrank F (labelSpan (F := F) d.a I) = 6 ∧
    finrank F (labelSpan (F := F) d.b I) = 6 ∧
    finrank F (labelSpan (F := F) d.c I) = 6 := by
  let D := d.toZornTrilinear.swapSecondThird.swapFirstSecond.toCoordinate
  let G := D.toZornTrilinear.swapSecondThird.swapFirstSecond.toCoordinate
  obtain ⟨hDA,hDB,hDC⟩ := zorn_output_cycle_preserves_circuit_conditions d hA hB hC
  obtain ⟨hGA,hGB,hGC⟩ := zorn_output_cycle_preserves_circuit_conditions D hDA hDB hDC
  have hD := zorn_six_wise_independent_of_five_wise_and_no_singular_six D hDA hDB hDC I hI
  have hG := zorn_six_wise_independent_of_five_wise_and_no_singular_six G hGA hGB hGC I hI
  have hGa : G.a = d.b := by
    funext i
    change polarDualCoordinates (zornConjugate (zornConjugate (polarDualCoordinates (d.b i)))) = d.b i
    rw [zornConjugate_involutive,polarDualCoordinates_involutive]
  rw [hGa] at hG
  have hMap : finrank F (labelSpan (F := F) D.a I) = finrank F (labelSpan (F := F) d.c I) :=
    finrank_labelSpan_unchanged_of_injective d.c I zornOutputCycleInputEquiv.symm.toLinearMap
      zornOutputCycleInputEquiv.symm.injective
  exact ⟨zorn_six_wise_independent_of_five_wise_and_no_singular_six d hA hB hC I hI,hG,hMap.symm.trans hD⟩

end OctonionRank
