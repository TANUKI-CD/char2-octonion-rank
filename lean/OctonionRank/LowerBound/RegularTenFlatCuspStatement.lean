import OctonionRank.LowerBound.RegularTenFlatIncidence

/-! The cuspidal-quartic interface between the curve analysis of the common-factor branch
and the terminal argument.

`RegularTenFlatCuspidalNormalForm F` says: whenever both sides of a canonical regular
ten-label flat have common factors, the ten square-root columns `rₜ`
(`RegularPairedData.r`, coordinatewise square roots of the common quadratic columns) lie,
after a linear change of coordinates, on the cuspidal quartic
`τ ↦ (1 + κ τ, τ², τ³, τ⁴)` at ten distinct nonzero parameters.  Concretely there are four
independent covectors `c₀,…,c₃`, a scalar `κ`, parameters `τ`, and scalars `lam` with
`cₖ · rₜ = lamₜ · ρₖ(τₜ)`.  Nothing about `κ` is required. -/

namespace OctonionRank

open Module

variable (F : Type*) [Field F]

/-- The cuspidal quartic `τ ↦ (1 + κ τ, τ², τ³, τ⁴)`. -/
def cuspCurve {F : Type*} [Field F] (κ τ : F) : Vec 4 F := ![1 + κ * τ, τ ^ 2, τ ^ 3, τ ^ 4]

/-- The square-root columns of a common-factor pair lie on a cuspidal quartic at ten distinct
nonzero parameters. -/
def RegularTenFlatCuspidalNormalForm [CharP F 2] [IsAlgClosed F] : Prop :=
  ∀ (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (T : Finset (Fin 18))
    (h : ZornRegularTenFlatCanonical d T),
    (regularTenFlatPairedData h).plusSide.CommonFactor F →
    (regularTenFlatPairedData h).minusSide.CommonFactor F →
    ∃ (c : Fin 4 → Vec 4 F) (κ : F) (τ lam : Fin 10 → F),
      LinearIndependent F c ∧ Function.Injective τ ∧ (∀ t, τ t ≠ 0) ∧
      ∀ t k, dot (c k) ((regularTenFlatPairedData h).r t) = lam t * cuspCurve κ (τ t) k

end OctonionRank
