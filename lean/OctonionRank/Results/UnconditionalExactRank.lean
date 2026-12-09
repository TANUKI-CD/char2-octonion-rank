import OctonionRank.Results.ExactRank
import OctonionRank.LowerBound.DeletedPlaneMixedPair
import OctonionRank.LowerBound.FourActiveExclusion

namespace OctonionRank

open SixWiseFlat

variable {F : Type*} [Field F] [CharP F 2] [IsAlgClosed F]

theorem zorn_no_eighteen :
    ¬ HasDecomposition (zornTensor : Tensor 8 8 8 F) 18 := by
  classical
  apply zorn_no_eighteen_of_circuit_exclusions zorn_no_five_circuit_unconditional
    zorn_no_singular_six_circuit_unconditional
  intro d hS
  have hS' : ZornSixWise d := hS
  by_cases hN : ZornNoTenFlat d
  · have hShort : ZornNoShort d := by
      refine ⟨?_, ?_, ?_⟩
      · intro x hx h4
        apply zorn_no_second_short (zornCycle d) hS'.cycle hN.cycle hx
        have hb : (zornCycle d).b = d.a := funext (zornCycle_b d)
        rwa [hb]
      · exact fun y hy h4 => zorn_no_second_short d hS' hN hy h4
      · intro z hz h4
        let e := zornCycle (zornCycle d)
        have hact : activeVectorLabels e.b (zornOutputCycleInputEquiv z) =
            activeVectorLabels d.c z := by
          exact activeVectorLabels_of_dot d.c e.b zornOutputCycleInputEquiv
            (zornCycle_cycle_dot_b d) z
        apply zorn_no_second_short e hS'.cycle.cycle hN.cycle.cycle
          (zornOutputCycleInputEquiv_ne_zero hz)
        rwa [hact]
    exact zorn_noTenFlat_impossible_of_no_short d hS' hN hShort
  · simp only [ZornNoTenFlat, not_forall] at hN
    obtain ⟨T, hT, hlt⟩ := hN
    have hsix (v : Fin 18 → Vec 8 F)
        (hv : ∀ I : Finset (Fin 18), I.card = 6 → Module.finrank F
          (labelSpan (F := F) v I) = 6)
        (h7 : ¬ 7 ≤ Module.finrank F (labelSpan (F := F) v T)) :
        Module.finrank F (labelSpan (F := F) v T) = 6 := by
      have := six_le_finrank_labelSpan v hv (S := T) (by omega)
      omega
    by_cases ha : 7 ≤ Module.finrank F (labelSpan (F := F) d.a T)
    · by_cases hb : 7 ≤ Module.finrank F (labelSpan (F := F) d.b T)
      · have hc : ¬ 7 ≤ Module.finrank F (labelSpan (F := F) d.c T) := fun hc =>
          hlt ⟨ha, hb, hc⟩
        let D := zornCycle d
        have hrD : Module.finrank F (labelSpan (F := F) D.a T) = 6 := by
          rw [finrank_labelSpan_of_dot d.c D.a zornOutputCycleInputEquiv (zornCycle_dot_a d)]
          exact hsix d.c (fun I hI => (hS I hI).2.2) hc
        exact zorn_no_regular_ten_flat D hS'.cycle T hT hrD
          (zorn_ten_flat_annihilator_regular D hS'.cycle T hT hrD)
      · let G := zornCycle (zornCycle d)
        have hGa : G.a = d.b := funext (zornCycle_cycle_a d)
        have hrG : Module.finrank F (labelSpan (F := F) G.a T) = 6 := by
          rw [hGa]
          exact hsix d.b (fun I hI => (hS I hI).2.1) hb
        exact zorn_no_regular_ten_flat G hS'.cycle.cycle T hT hrG
          (zorn_ten_flat_annihilator_regular G hS'.cycle.cycle T hT hrG)
    · have hra := hsix d.a (fun I hI => (hS I hI).1) ha
      exact zorn_no_regular_ten_flat d hS' T hT hra
        (zorn_ten_flat_annihilator_regular d hS' T hT hra)

omit [CharP F 2] [IsAlgClosed F] in
/-- The split octonion multiplication tensor has ordinary rank nineteen over
every field of characteristic two. -/
theorem rank_eq_19_characteristicTwo {K : Type*} [Field K] [CharP K 2] :
    tensorRank (zornTensor : Tensor 8 8 8 K) = 19 := by
  let : CharP (AlgebraicClosure (ZMod 2)) 2 :=
    charP_of_injective_ringHom (algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2))).injective 2
  exact rank_eq_19_characteristicTwo_of_no_eighteen zorn_no_eighteen

end OctonionRank
