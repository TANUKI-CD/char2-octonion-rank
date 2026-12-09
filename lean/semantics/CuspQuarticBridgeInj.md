# Injectivity of the diagonal and polar roots

Module: [CuspQuarticBridgeInj.lean](../OctonionRank/LowerBound/CuspQuarticBridgeInj.lean). Over `[Field F] [CharP F 2] [IsAlgClosed F]`, for a side frame `Q : SideFrame P s a` (module `CuspQuarticBridgeSide`; see [CuspQuarticBridgeIn](CuspQuarticBridgeIn.md) for `γ`, `ℓ`, `χ`). The statements hold for either side; the bridge applies them to `B.QP` (plus side, factor `a`) and `B.QM` (minus side, factor `b`). The module docstring also mentions the injectivity of the Hodge partner map; that statement, `ν_inj`, is proved in [CuspQuarticBridgeFrame](CuspQuarticBridgeFrame.md).

## Diagonal roots

* `exists_pair_partner`: for `a ≠ 0` and `φ ≠ 0`, there is `φ' ⊥ a` with `φ, φ'` pair-independent. The proof does not use `φ ⊥ a`.
* `bil_A_γ` (hypothesis `s.α = P.α`): for `φ, ψ ⊥ a`, `bil (s.A v) φ ψ = bil (P.X v) (γφ) (γψ)`. This is the side analogue of `xP`/`xM`, for an arbitrary side `s`.
* `γ_inj` (hypotheses `s.α = P.α`, `a ≠ 0`, `φ ⊥ a`, `γφ = 0`): then `φ = 0`. Proof: take a partner `φ'` and dual vectors `u, u'` with `u·φ = 1, u·φ' = 0, u'·φ = 0, u'·φ' = 1`. By `s.onto` some `v` has `s.A v = u ∧ u'`. Then `bil (u ∧ u') φ φ' = 1`, while `bil (X v) (γφ) (γφ') = 0`. So the diagonal-root map `a^⊥ → (F⁴)*` is injective, i.e. `g : R → k³` is surjective.

## Polar roots

* `ℓ_semi`: `ℓ(φ + c²ψ) = ℓφ + c·ℓψ` for all covectors `φ, ψ` (not only those annihilating `a`) and all `c`. So `ℓ` is additive and Frobenius-semilinear, because `ℓφ` is defined as the square root of a form that is linear in `φ`. The identity is checked on the labels after squaring and then lifted by `r_four`.
* `polar_mem_wedge`: if `a ≠ 0` and `a ∈ span{x, y}` whenever `x, y` are pair-independent, then the polar part of the dyad `x ⊗ y` is `a ∧ u` for some `u`. When `x, y` are dependent the polar part is zero.
* `ℓ_inj` (hypotheses `a ≠ 0`, the common-factor condition `hcf`, `finrank s.polarSpan = 3`, `φ ⊥ a`, `ℓφ = 0`): then `φ = 0`. Proof:
  * `ℓφ = 0` says `bil M χ φ = 0` for every polar part `M` of a label dyad, hence for all `M` in the polar span.
  * By `polar_mem_wedge` the polar span lies in `{a ∧ u}`, a space of dimension at most 3 (its kernel contains `a`). The hypothesis `finrank = 3` gives equality.
  * Taking `M = a ∧ eᵢ` gives `(χ·a) φᵢ = 0` (using `φ·a = 0`), and `χ·a ≠ 0`.

This is the only place where the condition `finrank polarSpan = 3` of `CommonFactor` is used in the bridge. `ℓ_inj` gives the independence of the polar roots (`indepL`, `indepL'` of `CuspCore`) through `ℓ_indep3` ([CuspQuarticBridgeBasis](CuspQuarticBridgeBasis.md)). Equivalently, `ℓ : R → k³` is surjective.

[Written proof](../../proofs/common_factor_quartic_intersection.pdf)
