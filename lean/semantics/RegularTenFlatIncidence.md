# Incidence of two common factors (regular ten-label flat)

Modules, in dependency order: `RegularTenFlatWedge`, `RegularTenFlatCoords`,
`RegularTenFlatIncidence`. All hold over `[Field F] [CharP F 2]`, and over `[IsAlgClosed F]` where
square roots are taken.

## RegularTenFlatWedge
This module is pure linear algebra on `4 × 4` matrices.
* `bil M u v = ∑ uᵢ Mᵢⱼ vⱼ`.
* `wedge a u = a uᵀ + u aᵀ`, the bivector `a ∧ u`.
* `StarVanish a M`: `bil M φ ψ = 0` for all covectors `φ, ψ` with `dot φ a = dot ψ a = 0`. This
  is the condition `M ∈ a ∧ k⁴`.

Main facts:
* `starVanish_iff`: an alternating `M` satisfies `StarVanish a M` iff `M = wedge a u` for some
  `u`, provided `a ≠ 0`.
* `star_inter`: for independent `κ, κ'`, an alternating matrix in both stars is a multiple of
  `wedge κ κ'`.
* `mulVec_eq_zero_of_hodge_star`: if `hodgeAlt M ∈ b ∧ k⁴` then `M b = 0`.
* `hodge_wedge_star`: if `a, u ⊥ b` then `hodgeAlt (wedge a u) ∈ b ∧ k⁴`. The proof uses the
  characteristic-two identity `bil (hodgeAlt (wedge a u)) φ ψ = det[a; u; φ; ψ]`, which is
  `bil_hodge_wedge_det`.
* `wedge_eq_zero_of_mulVec`: if `dot a b ≠ 0` and `(wedge a u) b = 0` then `wedge a u = 0`.

## RegularTenFlatCoords
These are the common quadratic coordinates of the paired data `P : RegularPairedData F`.
* `P.relKer` is the space of `g : Fin 10 → F` with `∑ gₜ αₜ = 0`. It has dimension 4
  (`finrank_relKer`), because the `αₜ` span `F⁶` by six-wise independence.
* `P.w t` is the column of a basis (`wBasis`). Two lemmas describe it:
  * `exists_w_coeff`: every relation-orthogonal label function is `t ↦ dot c (w t)`.
  * `w_four`: a nonzero `c` vanishes on at most three `w t`.
* `P.r t = vecSqrt (P.w t)` is the coordinatewise square root.
* `P.X v = ∑ₜ αₜ(v) rₜ rₜᵀ` is alternating (`X_isAlt`). `XLin` is the same map as a linear map.
* `side_root`: let a side `s` have `α = P.α` and a common factor `a`. Then there is
  `γ : F⁴ → F⁴` such that
  `bil (s.A v) φ ψ = bil (P.X v) (γ φ) (γ ψ)` for all covectors `φ, ψ ⊥ a`.
  In matrix form this is `π A πᵀ = γ X γᵀ`, where `π` is the projection modulo `a`. Here `γ φ` is the square root of the
  coefficient vector of `t ↦ (φ·xₜ)(φ·yₜ)`.

## RegularTenFlatIncidence
* `star_transfer`: let a side identity hold for a surjective alternating family `B`. Then there is
  `κ ≠ 0` with `StarVanish a (B v) ↔ StarVanish κ (X v)` for every `v`.
* `RegularPairedData.commonFactor_incidence`: let `a ≠ 0` be a common factor of the plus side
  (`P.x, P.y`) and `b ≠ 0` one of the minus side (`P.x', P.y'`). Then:
  * `dot a b = 0`;
  * there is a `v ≠ 0` with `P.X v = 0`;
  * every `v` with `P.X v = 0` has `zornAltPlus v = wedge a u` for some `u` with `dot u b = 0`.
* `regularTenFlat_commonFactor_incidence` states the same for `regularTenFlatPairedData h` under
  both `CommonFactor` hypotheses.

Consequences:
* `a₊ · a₋ = 0` is the incidence of the two common factors.
* A nonzero kernel of `X` on `D` means rank `X|_D ≤ 5`, so `I₂ ≥ 1`.
* The kernel lies in `{a ∧ u : u ⊥ b}`, which is two-dimensional. Hence `rank X|_D ≥ 4` and
  `I₂ ≤ 2`.

Here `D = {(αₜ(v))ₜ}` and `I₂` is the space of quadrics through the `rₜ`. The proof splits into
explicit cases: whether `a · b` vanishes, and whether `κ₊, κ₋` are independent.

[Written proof](../../proofs/maximal_flat_polar_obstructions.pdf)
