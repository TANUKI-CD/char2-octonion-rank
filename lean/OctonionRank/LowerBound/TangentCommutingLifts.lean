import OctonionRank.LowerBound.CommutingLifts

namespace OctonionRank

open Module

section Commuting

variable {R E L : Type*} [CommRing R] [AddCommGroup E] [Module R E]
  [AddCommGroup L] [Module R L]

/-- If the two lifted images of an input have specified representatives,
commuting the lifts expresses their difference through the hidden kernel. -/
theorem commuting_lift_difference_mem
    (B : E →ₗ[R] L) (C : L →ₗ[R] E) (X Y : L →ₗ[R] L)
    (hComm : Function.Commute X Y) (v u w : E)
    (hX : C (X (B v)) = C (B u)) (hY : C (Y (B v)) = C (B w)) :
    C (Y (B u)) - C (X (B w)) ∈
      (LinearMap.ker C).map (C.comp X) ⊔ (LinearMap.ker C).map (C.comp Y) := by
  have hx : X (B v) - B u ∈ LinearMap.ker C := by
    rw [LinearMap.mem_ker, map_sub, hX, sub_self]
  have hy : Y (B v) - B w ∈ LinearMap.ker C := by
    rw [LinearMap.mem_ker, map_sub, hY, sub_self]
  have hl : C (X (Y (B v) - B w)) ∈
      (LinearMap.ker C).map (C.comp X) ⊔ (LinearMap.ker C).map (C.comp Y) :=
    Submodule.mem_sup_left ⟨_, hy, rfl⟩
  have hr : C (Y (X (B v) - B u)) ∈
      (LinearMap.ker C).map (C.comp X) ⊔ (LinearMap.ker C).map (C.comp Y) :=
    Submodule.mem_sup_right ⟨_, hx, rfl⟩
  have h := Submodule.sub_mem _ hl hr
  rw [map_sub, map_sub, map_sub, map_sub, hComm (B v), sub_sub_sub_cancel_left] at h
  exact h

end Commuting

section Dimension

variable {F E L Z : Type*} [Field F] [AddCommGroup E] [Module F E]
  [AddCommGroup L] [Module F L] [Module.Finite F L] [AddCommGroup Z] [Module F Z]

/-- Each quotient image of the hidden kernel loses the lifted subspace
that the corresponding tangent operator carries into the quotient kernel. -/
theorem tangent_commuting_finrank
    (B : E →ₗ[F] L) (C : L →ₗ[F] E) (X Y : L →ₗ[F] L)
    (q : E →ₗ[F] Z) (V : Submodule F E) (W : Submodule F Z)
    (hBV : V.map B ≤ LinearMap.ker C)
    (hXV : ∀ v ∈ V, q (C (X (B v))) = 0)
    (hYV : ∀ v ∈ V, q (C (Y (B v))) = 0)
    (hW : W ≤ (LinearMap.ker C).map (q.comp (C.comp X)) ⊔
      (LinearMap.ker C).map (q.comp (C.comp Y))) :
    finrank F W + 2 * finrank F (V.map B) ≤ 2 * finrank F (LinearMap.ker C) := by
  let K := LinearMap.ker C
  let f (D : L →ₗ[F] L) := (q.comp (C.comp D)).domRestrict K
  have hRange (D : L →ₗ[F] L) :
      LinearMap.range (f D) = K.map (q.comp (C.comp D)) := by
    rw [show f D = (q.comp (C.comp D)).domRestrict K from rfl, LinearMap.range_domRestrict]
  have hSmall (D : L →ₗ[F] L) (hD : ∀ v ∈ V, q (C (D (B v))) = 0) :
      finrank F (LinearMap.range (f D)) + finrank F (V.map B) ≤ finrank F K := by
    let i : (V.map B) →ₗ[F] K := Submodule.inclusion hBV
    have hInj : Function.Injective i := Submodule.inclusion_injective hBV
    have hIncl : LinearMap.range i ≤ LinearMap.ker (f D) := by
      rintro z ⟨⟨b, hb⟩, rfl⟩
      obtain ⟨v, hv, rfl⟩ := hb
      exact hD v hv
    have hle := Submodule.finrank_mono hIncl
    rw [LinearMap.finrank_range_of_inj hInj] at hle
    exact (Nat.add_le_add_left hle _).trans_eq (f D).finrank_range_add_finrank_ker
  have hMap : W ≤ LinearMap.range (f X) ⊔ LinearMap.range (f Y) := by
    rwa [hRange, hRange]
  have hSum := Submodule.finrank_mono hMap
  have hSup := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range (f X)) (LinearMap.range (f Y))
  have hLeft := hSmall X hXV
  have hRight := hSmall Y hYV
  change finrank F W + 2 * finrank F (V.map B) ≤ 2 * finrank F K
  omega

end Dimension

end OctonionRank
