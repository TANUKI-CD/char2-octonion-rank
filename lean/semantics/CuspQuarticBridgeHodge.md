# The Hodge partner identity (`hodge_partner`)

Module: [CuspQuarticBridgeHodge.lean](../OctonionRank/LowerBound/CuspQuarticBridgeHodge.lean). One theorem, over `[Field F] [CharP F 2]`.

```
theorem hodge_partner [CharP F 2] (v : Vec 6 F) (a p b w : Vec 4 F) (hba : dot b a = 0)
    (hbp : dot b p = 0) (hbw : dot b w = 1) :
    bil (zornAltMinus v) a p = bil (zornAltPlus v) b (cross3 w a p)
```

**Objects.** `v ∈ F⁶` is a point of the Zorn six-space. `zornAltPlus v` and `zornAltMinus v` are the two alternating `4 × 4` blocks of left multiplication by the corresponding split-octonion element: the upper-right (plus) and lower-left (minus) off-diagonal blocks of the regular ten-label flat (`RegularTenFlatData`). `bil M u u' = ∑ uᵢ Mᵢⱼ u'ⱼ`. `cross3 w a p` is the 4-dimensional cross product (`CuspQuarticCross`): the covector `z ↦ det(w, a, p, z)`, which annihilates `w`, `a`, and `p`.

**Roles in the bridge.** `a` is the plus common factor and `b` the minus common factor, with `a · b = 0` (incidence). Inside `BridgeIn` the arguments are passed as `(v, B.a, ψ, B.b, B.w)`:
* `p = ψ` is a minus covector annihilating `b`;
* `a` is itself a minus covector annihilating `b`;
* `w` is a fixed vector with `b · w = 1`.

The theorem says that the minus block entry at `(a, ψ)` equals the plus block entry at `(b, ν_ψ)`, where `ν_ψ = cross3 w a ψ` is a plus covector annihilating `a`. This holds for every `v`.

**Meaning.** The minus block is the Hodge dual of the plus block (`zornAltMinus_eq_hodge` in `RegularTenFlatHodge`). The identity is a coordinate form of this duality for the particular pairs used in the bridge. The hypotheses say that `a` and `ψ` both lie in `b^⊥`. The statement holds for every `w` with `b · w = 1`. The bridge fixes one such `w` (in `exists_bridgeIn` it is `(b i)⁻¹ eᵢ` for a coordinate with `b i ≠ 0`), and this choice fixes the partner map `ψ ↦ ν_ψ`. The Lean proof does not use the Hodge operator: it is one polynomial certificate, a `linear_combination` with multiples of the three hypotheses and of `2 = 0`.

This is the source of the Hodge quadric `(γ₋a)(γ₋ψ) + (γ₊b)(γ₊ν_ψ) + c² = 0` at the labels ([CuspQuarticBridgeIn](CuspQuarticBridgeIn.md)). It is also the source of the injectivity of `ψ ↦ ν_ψ` modulo `a` (`ν_inj`, [CuspQuarticBridgeFrame](CuspQuarticBridgeFrame.md)).

[Written proof](../../proofs/common_factor_quartic_intersection.pdf)
