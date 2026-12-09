import OctonionRank.LowerBound.CuspSideShape

/-! The cuspidal side forms: the cuspidal parametrization of the square-root columns gives
both common-factor sides cuspidal normal forms `g = (C, X²C, U)`, `ℓ = (X²h, X³h, L)` with
`C = 1 + κX + μX²`, `deg h ≤ 1`, `L(0) ≠ 0`, and the common value
`μ = P₂ / P₀ - κ²`, `P = ∏ₜ (X - τₜ)`. -/

namespace OctonionRank

open Module Polynomial

variable {F : Type*} [Field F] [CharP F 2] [IsAlgClosed F]

/-- One common-factor side with a cusp frame has the cuspidal side form with
`μ = cuspMu Q`. -/
theorem cuspSide_exists_form {P : RegularPairedData F} (Q : CuspFrame P) (s : RegularSide F)
    (hα : s.α = P.α) {a : Vec 4 F} (ha : a ≠ 0)
    (hcf : ∀ t, PairIndependent (s.x t) (s.y t) → a ∈ Submodule.span F {s.x t, s.y t})
    (h3 : finrank F s.polarSpan = 3) : Nonempty (CuspSideForm Q s.x s.y a (cuspMu Q)) := by
  obtain ⟨S⟩ := exists_cuspSideData Q s hα ha hcf
  obtain ⟨S', hG1, hL1, γ, hγ, hW⟩ := S.exists_normal ha hcf h3
  exact S'.normal_toForm hG1 hL1 hγ hW

variable (F) in
/-- The cuspidal normal form of the square-root columns gives the cuspidal side forms of both
common-factor sides, with a common `μ`. -/
theorem regularTenFlat_cusp_side_forms (hC : RegularTenFlatCuspidalNormalForm F) :
    RegularTenFlatCuspSideForms F := by
  intro d T h hP hM
  obtain ⟨c, κ, τ, lam, hc, hτ, hne, hcurve⟩ := hC d T h hP hM
  let Q : CuspFrame (regularTenFlatPairedData h) := ⟨c, κ, τ, lam, hc, hτ, hne, hcurve⟩
  obtain ⟨h3P, a, ha, hcfP⟩ := hP
  obtain ⟨h3M, b, hb, hcfM⟩ := hM
  exact ⟨Q, a, b, cuspMu Q, ha, hb,
    cuspSide_exists_form Q (regularTenFlatPairedData h).plusSide rfl ha hcfP h3P,
    cuspSide_exists_form Q (regularTenFlatPairedData h).minusSide rfl hb hcfM h3M⟩

end OctonionRank
