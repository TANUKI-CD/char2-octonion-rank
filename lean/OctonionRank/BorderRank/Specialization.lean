import OctonionRank.BorderRank.Basic
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-! A point of the affine secant cone is a residue of the generic sum of pure
tensors. The residue field is allowed to extend the field of the given point. -/
namespace OctonionRank
open MvPolynomial IsLocalRing

private theorem valuation_of_kernel_inclusion {P F L : Type*} [CommRing P] [Field F] [Field L]
    (f : P →+* L) (g : P →+* F) (h : RingHom.ker f ≤ RingHom.ker g) :
    ∃ (V : ValuationSubring L) (u : P →+* V),
      (∀ p, (u p : L) = f p) ∧ (∀ p, g p = 0 → residue V (u p) = 0) := by
  let v := f.rangeRestrict
  have hv : RingHom.ker v ≤ RingHom.ker g := fun x hx =>
    h (show x ∈ RingHom.ker f from congrArg Subtype.val (RingHom.mem_ker.mp hx))
  let a := v.liftOfSurjective f.rangeRestrict_surjective ⟨g, hv⟩
  obtain ⟨V, hV, hm⟩ := (RingHom.ker a).image_subset_nonunits_valuationSubring (RingHom.ker_ne_top a)
  let u := (Subring.inclusion hV).comp v
  refine ⟨V, u, fun _ => rfl, fun p hp => (residue_eq_zero_iff _).2 ?_⟩
  apply V.coe_mem_nonunits_iff.mp
  apply hm
  refine ⟨v p, ?_, rfl⟩
  exact (v.liftOfSurjective_comp_apply f.rangeRestrict_surjective ⟨g, hv⟩ p).trans hp

abbrev SecantParameterRing (F : Type*) [Field F] (m n p r : ℕ) :=
  MvPolynomial (DecompositionVariable m n p r) F

/-- In the fraction field of the parameter ring the coordinates are independent
indeterminates, before any specialization of the sum of pure tensors. -/
theorem borderRankLE_valuative {F : Type*} [Field F] {m n p r : ℕ}
    {T : Tensor m n p F} (h : BorderRankLE T r) :
    ∃ (V : ValuationSubring (FractionRing (SecantParameterRing F m n p r)))
      (φ : F →+* ResidueField V) (q : TensorCoordinate m n p → V),
      (∀ i, (q i : FractionRing (SecantParameterRing F m n p r)) =
        algebraMap (SecantParameterRing F m n p r) _ (genericDecomposition m n p r i)) ∧
      (∀ i, residue V (q i) = φ (tensorCoordinates T i)) := by
  let R := SecantParameterRing F m n p r
  let L := FractionRing R
  let ι := algebraMap R L
  let f := ι.comp (bind₁ (genericDecomposition (F := F) m n p r)).toRingHom
  let g := MvPolynomial.eval (tensorCoordinates T)
  have hker : RingHom.ker f ≤ RingHom.ker g := by
    intro x hx
    apply h
    apply IsFractionRing.injective R L
    exact (RingHom.mem_ker.mp hx).trans (map_zero ι).symm
  obtain ⟨V, u, hu, hz⟩ := valuation_of_kernel_inclusion f g hker
  refine ⟨V, (residue V).comp (u.comp C), fun i => u (X i), ?_, ?_⟩
  · intro i
    rw [hu]
    simp [f, ι, R, L]
  · intro i
    have he := hz (X i - C (tensorCoordinates T i)) (by simp [g])
    simpa only [map_sub, sub_eq_zero, RingHom.comp_apply] using he

end OctonionRank
