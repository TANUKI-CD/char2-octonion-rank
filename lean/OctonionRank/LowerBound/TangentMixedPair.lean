import OctonionRank.LowerBound.ActiveTangentFactors

namespace OctonionRank
namespace SixWiseFlat

open Module

variable {F : Type*} [Field F] [CharP F 2]

/-- A nonzero input in a regular four-space has a polar mate and two
mutually paired tangent directions in the same four-space. -/
theorem tangent_directions_of_regular_four
    {H : Submodule F (Vec 8 F)} (hH : finrank F H = 4) (hReg : ZornPolarRegular H)
    {p : Vec 8 F} (hp : p ∈ H) (hp0 : p ≠ 0) :
    ∃ m ∈ H, ∃ y ∈ H, ∃ z ∈ H,
      zornPolar p m = 1 ∧ zornPolar p y = 0 ∧ zornPolar p z = 0 ∧ zornPolar y z = 1 := by
  obtain ⟨m, hm, hpm⟩ := hReg p hp hp0
  let W := pairOrthogonal H p m
  have hWp : finrank F W + 2 = 4 := by
    rw [← hH]
    exact pairOrthogonal_finrank_of_self H hp hm (zornPolar_alternating p)
      (zornPolar_alternating m) hpm
  have hW := pairOrthogonal_regular_of_self hReg hp hm (zornPolar_alternating p)
    (zornPolar_alternating m) hpm
  have hbot : W ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hWp
    omega
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  obtain ⟨z, hz, hyz⟩ := hW y hy hy0
  have hy' := (mem_pairOrthogonal H p m y).mp hy
  have hz' := (mem_pairOrthogonal H p m z).mp hz
  exact ⟨m, hm, y, hy'.1, z, hz'.1, hpm, hy'.2.1, hz'.2.1, hyz⟩

/-- The two correction columns and rows at a null input in the absence
of short inputs. The injectivity and surjectivity conclusions let the
kernel calculation be applied over the dual numbers as well. -/
theorem field_tangent_mixed_test [IsAlgClosed F]
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (hS : ZornSixWise d) (hN : ZornNoTenFlat d) (hShort : ZornNoShort d)
    {p y z : Vec 8 F} (hp : p ≠ 0) (hn : zornNorm p = 0)
    (hI : (activeLabels d p).card ≤ 12) (i j : Fin 18)
    (hpy : zornPolar p y = 0) (hpz : zornPolar p z = 0) (hyz : zornPolar y z = 1)
    (hAway : ∀ k ∉ activeLabels d p, k ≠ i → k ≠ j →
      dot (d.a k) y = 0 ∧ dot (d.a k) z = 0) :
    let A := tangentPairColumns (zorn (zornConjugate p) (d.c i))
      (zorn (zornConjugate p) (d.c j))
    let B := tangentPairRows (d.b i) (d.b j)
    Function.Injective A ∧ Function.Surjective (B.comp (zornLeft (zornConjugate p))) ∧
      ∀ t, B (A t) = 0 := by
  classical
  dsimp only
  let I := activeLabels d p
  have hm : I.card = 12 := le_antisymm hI (twelve_active_of_no_short d hS hN hShort hp hn)
  obtain ⟨_, hB, hC⟩ := eleven_spans_of_no_short d hS hShort (by omega : 11 ≤ I.card)
  have hExact := tangent_active_exact d hp hn hm hB hC
  have hc0 : zornConjugate p ≠ 0 := by
    intro hz
    apply hp
    rw [← zornConjugate_involutive p, hz]
    simp [zornConjugate]
  have hcN : zornNorm (zornConjugate p) = 0 := by rwa [zornNorm_conjugate]
  have hRange : (zornLeft (zornConjugate p)).ker = (zornLeft p).range := by
    simpa only [zornConjugate_involutive] using zornLeft_ker_eq_range_conjugate hc0 hcN
  let w : I → Fˣ := fun k => Units.mk0 _ ((mem_activeLabels d p k).mp k.2)
  apply two_corrections_eq_kernel _ _ _ (zornLeft_four_at_null hc0 hcN)
  intro v hv ht
  have hv' : zorn p v = 0 := by
    exact LinearMap.mem_ker.mp ((zornLeft_ker_eq_range_conjugate hp hn).symm ▸ hv)
  have hi := congrFun ht 0
  have hj := congrFun ht 1
  change dot (d.b i) v = 0 at hi
  change dot (d.b j) v = 0 at hj
  apply zorn_two_correction_cover d I i j w (fun _ => rfl)
    (fun k hk => by simpa [I, mem_activeLabels] using hk) hAway
    hRange.le hExact.le hpy hpz hyz hv' hi hj

end SixWiseFlat
end OctonionRank
