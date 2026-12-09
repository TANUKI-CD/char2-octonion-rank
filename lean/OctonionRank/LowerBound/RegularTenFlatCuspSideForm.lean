import OctonionRank.LowerBound.RegularTenFlatCuspPoly

/-! The cuspidal normal form of one side (the cuspidal coordinate
condition), stated directly on the dyad factors.

On a side with factors `x, y` and common factor `a`, a `CuspSideForm` consists of a basis
`ξ₀, ξ₁, ξ₂` of the covectors annihilating `a` and a covector `χ` with `χ · a = 1` such that,
along the cuspidal parametrization `Q`,
* `(ξᵢ · xₜ)(ξⱼ · yₜ) = lamₜ² gᵢ(τₜ) gⱼ(τₜ)` with `g = (C, X² C, U)`,
* `(ξᵢ · xₜ)(χ · yₜ) + (χ · xₜ)(ξᵢ · yₜ) = lamₜ² ℓᵢ(τₜ)²` with `ℓ = (X² h, X³ h, L)`,
where `C = 1 + κX + μX²`, `U, L` are cuspidal sections, `deg h ≤ 1`, and `L(0) ≠ 0`.

`RegularTenFlatCuspSideForms F` asserts such forms on both sides with a common `μ`; it is
the hypothesis of the terminal argument. -/

namespace OctonionRank

open Module Polynomial

variable {F : Type*} [Field F]

/-- `C = 1 + κX + μX²`. -/
noncomputable def cuspC (κ μ : F) : F[X] := 1 + Polynomial.C κ * X + Polynomial.C μ * X ^ 2

/-- The diagonal square-root vector `g = (C, X²C, U)`. -/
noncomputable def cuspG (κ μ : F) (eU : Vec 4 F) : Fin 3 → F[X] :=
  ![cuspC κ μ, X ^ 2 * cuspC κ μ, cuspPoly κ eU]

/-- The polar square-root vector `ℓ = (X²h, X³h, L)`. -/
noncomputable def cuspL (κ : F) (h : F[X]) (eL : Vec 4 F) : Fin 3 → F[X] :=
  ![X ^ 2 * h, X ^ 3 * h, cuspPoly κ eL]

/-- The cuspidal normal form of one side. -/
structure CuspSideForm [CharP F 2] [IsAlgClosed F] {P : RegularPairedData F} (Q : CuspFrame P)
    (x y : Fin 10 → Vec 4 F) (a : Vec 4 F) (μ : F) where
  ξ : Fin 3 → Vec 4 F
  χ : Vec 4 F
  indep : LinearIndependent F ξ
  perp : ∀ j, dot (ξ j) a = 0
  unit : dot χ a = 1
  eU : Vec 4 F
  eL : Vec 4 F
  h : F[X]
  hdeg : h.natDegree ≤ 1
  L0 : eL 0 ≠ 0
  gram : ∀ t i j, dot (ξ i) (x t) * dot (ξ j) (y t) =
    Q.lam t ^ 2 * ((cuspG Q.κ μ eU i).eval (Q.τ t) * (cuspG Q.κ μ eU j).eval (Q.τ t))
  polar : ∀ t i, dot (ξ i) (x t) * dot χ (y t) + dot χ (x t) * dot (ξ i) (y t) =
    Q.lam t ^ 2 * ((cuspL Q.κ h eL i).eval (Q.τ t)) ^ 2

variable (F)

/-- Both sides of a common-factor pair have cuspidal normal forms with a common `μ`. -/
def RegularTenFlatCuspSideForms [CharP F 2] [IsAlgClosed F] : Prop :=
  ∀ (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (T : Finset (Fin 18))
    (h : ZornRegularTenFlatCanonical d T),
    (regularTenFlatPairedData h).plusSide.CommonFactor F →
    (regularTenFlatPairedData h).minusSide.CommonFactor F →
    ∃ (Q : CuspFrame (regularTenFlatPairedData h)) (a b : Vec 4 F) (μ : F),
      a ≠ 0 ∧ b ≠ 0 ∧
      Nonempty (CuspSideForm Q (regularTenFlatPairedData h).x (regularTenFlatPairedData h).y a μ) ∧
      Nonempty (CuspSideForm Q (regularTenFlatPairedData h).x' (regularTenFlatPairedData h).y' b μ)

end OctonionRank
