# No cubic curve through eight labels (`cubic_false`)

Module: [CuspQuarticCubic.lean](../OctonionRank/LowerBound/CuspQuarticCubic.lean). Over `[Field F] [CharP F 2]`, for `D : CuspCore F` ([CuspQuarticCore](CuspQuarticCore.md)).

## Helpers

* `poly_zero_of_roots p S s hs h hd`: if `p` vanishes at `s t` for all `t ∈ S`, the parameters `s` are injective on `S`, and `natDegree p < |S|`, then `p = 0`. This is the root count used throughout; "distinct parameters" is always the hypothesis `Set.InjOn s S`.
* `natDegree_le_of_X_pow_mul`, `natDegree_le_of_X_mul`: degree bounds from `Xⁿ p`. They give `deg P ≤ deg σ − 2` from `pull σ xB = X² P` and `deg H ≤ deg σ − 1` from `pull σ lB = X H`.
* `form_zero`: a covector whose pullback along a curve through at least four labels is zero is itself zero (by `D.four`). Unlike `line_false`, it needs no scalar condition.
* `lA_ne_zero`, `xA_ne_zero`: from `indepL` and `indepM`.

## `cubic_false`

```
theorem cubic_false [CharP F 2] {σ} (hdeg : ∀ k, (σ k).natDegree ≤ 3)
    (hB : pull σ D.xB = X ^ 2 * pull σ D.xA) (hL : pull σ D.lB = X * pull σ D.lA)
    {S μ s} (h : D.OnCurve σ S μ s) (hμ : ∀ t ∈ S, μ t ≠ 0) (hs : Set.InjOn s S)
    (hS : 8 ≤ S.card) : False
```

The curve `σ` is any vector of polynomials of degree at most three satisfying the two parameter relations `hB`, `hL` (which hold for `ρ` and for every quotient of `ρ` by a common divisor, see [CuspQuarticBaseFree](CuspQuarticBaseFree.md)). At least eight labels lie on it with nonzero scalars and distinct parameters. The curve need not be a twisted cubic, and no irreducibility is assumed.

Proof.
1. Degrees: `deg P ≤ 1`, `deg H ≤ 2`, `deg Xp ≤ 3`, `deg L ≤ 3`, so the plus residual `resP σ = P L² + Xp H²` has degree at most seven. It vanishes at the at least eight distinct label parameters, so it is identically zero.
2. `H ≠ 0` and `P ≠ 0` by `form_zero`, so `deriv_of_split` gives `(P Xp)' = 0`.
3. With `P = p0 + p1 X`: if `p1 ≠ 0`, `line_of_deriv` gives a line through four labels. If `p1 = 0`, then `Xp = x0 + x2 X²` and `P = p0 ≠ 0`, so the covector `p0 x3 + x0 xA + x2 xB` pulls back to zero (in characteristic two), again a line with nonzero `x3` coefficient (`line_false`).

So the plus diagonal-root values of eight labels on a cubic always lie on a line, which `four` and `indepM` forbid.

[Written proof](../../proofs/common_factor_quartic_intersection.pdf)
