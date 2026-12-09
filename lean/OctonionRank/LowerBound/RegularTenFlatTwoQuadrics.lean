import OctonionRank.LowerBound.RegularTenFlatCuspStatement

/-! The two-quadrics interface.

`RegularTenFlatTwoQuadrics F`: whenever both sides of a canonical regular ten-label flat have
common factors, at least two independent quadratic forms vanish at all ten square-root columns
`rₜ` (`RegularPairedData.r`).  A quadratic form is represented by a matrix `M` through
`v ↦ bil M v v = ∑ᵢⱼ Mᵢⱼ vᵢ vⱼ`; independence is independence as functions on `F⁴`, so the
representation by matrices plays no role. -/

namespace OctonionRank

open Module

variable (F : Type*) [Field F]

/-- Two independent quadrics pass through the ten square-root columns. -/
def RegularTenFlatTwoQuadrics [CharP F 2] [IsAlgClosed F] : Prop :=
  ∀ (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (T : Finset (Fin 18))
    (h : ZornRegularTenFlatCanonical d T),
    (regularTenFlatPairedData h).plusSide.CommonFactor F →
    (regularTenFlatPairedData h).minusSide.CommonFactor F →
    ∃ M₁ M₂ : Matrix (Fin 4) (Fin 4) F,
      (∀ t, bil M₁ ((regularTenFlatPairedData h).r t) ((regularTenFlatPairedData h).r t) = 0) ∧
      (∀ t, bil M₂ ((regularTenFlatPairedData h).r t) ((regularTenFlatPairedData h).r t) = 0) ∧
      ∀ c₁ c₂ : F, (∀ v : Vec 4 F, bil (c₁ • M₁ + c₂ • M₂) v v = 0) → c₁ = 0 ∧ c₂ = 0

end OctonionRank
