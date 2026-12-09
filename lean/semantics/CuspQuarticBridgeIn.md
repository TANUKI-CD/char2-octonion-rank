# Bridge input `BridgeIn` and the Hodge quadric

Module: [CuspQuarticBridgeIn.lean](../OctonionRank/LowerBound/CuspQuarticBridgeIn.lean). Over `[Field F] [CharP F 2] [IsAlgClosed F]`, for `P : RegularPairedData F`. The group overview is [CuspQuarticBridge](CuspQuarticBridge.md).

## Conventions

`P` carries ten labels `t : Fin 10`, coefficients `α t ∈ F⁶`, the plus (upper-right) dyads `x t ⊗ y t`, and the minus (lower-left) dyads `x' t ⊗ y' t`, summing along the six-space to `zornAltPlus v` and `zornAltMinus v`. `P.r t ∈ F⁴` are the square-root columns. `P.X v = ∑ₜ αₜ(v) rₜ rₜᵀ` is the alternating matrix of `v` on the column space (`RegularTenFlatCoords`). "Plus covectors" are covectors `φ` with `φ · a = 0`. "Minus covectors" are covectors `ψ` with `ψ · b = 0`.

A `SideFrame P s a` (module `CuspQuarticBridgeSide`) gives, on a side `s` with common factor `a`, the diagonal roots `γ` with `(φ·xₜ)(ψ·yₜ) = (γφ·rₜ)(γψ·rₜ)` for `φ, ψ ⊥ a`. It also gives the polar roots `ℓ` with `(χ·xₜ)(φ·yₜ) + (φ·xₜ)(χ·yₜ) = (ℓφ·rₜ)²` for a fixed `χ` with `χ·a ≠ 0`. `γ` applied to a basis of `a^⊥` is the map `g : R → k³`, and `ℓ` is the polar map.

## `BridgeIn P`

Fields:
* `a, b`: nonzero, with `a · b = 0`. They are the plus and minus common factors.
* `hker`: every `v` with `P.X v = 0` has `zornAltPlus v = a ∧ u` for some `u` with `u · b = 0`.
* `QP : SideFrame P P.plusSide a`, `QM : SideFrame P P.minusSide b`.
* `w` with `b · w = 1`.
* `hcfP`, `hcfM`: the common-factor conditions (every rank-two plus dyad `{xₜ, yₜ}` spans a plane containing `a`, and likewise for the minus dyads and `b`).
* `hpolP`, `hpolM`: both polar spans have dimension 3.

The structure is filled in `exists_bridgeIn` (see [CuspQuarticFinal](CuspQuarticFinal.md)), from `regularTenFlat_commonFactor_incidence` ([RegularTenFlatIncidence](RegularTenFlatIncidence.md)) and from the two `CommonFactor` hypotheses. Two things are left out on purpose. The incidence theorem also provides a nonzero kernel vector of `X`, which the bridge never uses. And `a, b` are the factors returned by the incidence theorem, not the witnesses inside `CommonFactor`.

## Statements

* `hba`: `b · a = 0`.
* `xP`, `xM`: for plus covectors `φ, ψ`, `bil (zornAltPlus v) φ ψ = bil (P.X v) (γ₊φ) (γ₊ψ)`, and the minus analogue with `zornAltMinus`. So on `a^⊥ × a^⊥` the plus block is the pullback of `X v` along `γ₊`. In other words, `Λ²g₊ ∘ X` is the projected plus map.
* `ν ψ = cross3 w a ψ`: the Hodge partner of a minus covector. `ν_perp` (it annihilates `a`, so it is a plus covector) and `ν_lin` (linearity).
* `hodgeX`: for a minus covector `ψ` and every `v`, `X v (γ₋a, γ₋ψ) = X v (γ₊b, γ₊ν_ψ)`. This is `hodge_partner` ([CuspQuarticBridgeHodge](CuspQuarticBridgeHodge.md)) transported through `xM` and `xP`. Here `a` is used as a minus covector and `b` as a plus covector, which is legitimate because `a · b = 0`.
* `hodge_label`: for a minus covector `ψ` there is `c ∈ F⁴` with
  `(γ₋a·rₜ)(γ₋ψ·rₜ) + (γ₊b·rₜ)(γ₊ν_ψ·rₜ) + (c·rₜ)² = 0` for all ten labels.
  Proof: by `hodgeX`, the label function `gₜ = (γ₋a·rₜ)(γ₋ψ·rₜ) + (γ₊b·rₜ)(γ₊ν_ψ·rₜ)` is a relation on the coefficients `αₜ` (in characteristic two the difference is a sum). Every such relation is `c' · wₜ` with `wₜ = rₜ^{[2]}` (`exists_w_coeff`), and `c' · wₜ = (√c' · rₜ)²`.

`hodge_label` with `ψ = ψ₃` becomes the field `hodge` of `CuspCore` ([CuspQuarticBridgeBuild](CuspQuarticBridgeBuild.md)).

[Written proof](../../proofs/common_factor_quartic_intersection.pdf)
