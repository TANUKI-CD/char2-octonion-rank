# The line-or-conic exclusion (`conic_false`)

Module: [CuspQuarticConic.lean](../OctonionRank/LowerBound/CuspQuarticConic.lean). Over `[Field F] [CharP F 2]`, for `D : CuspCore F` ([CuspQuarticCore](CuspQuarticCore.md)). It uses `OnCurve`, `line_false`, and the derivative formulas of [CuspQuarticLine](CuspQuarticLine.md).

## `line_of_deriv`

Hypotheses: `OnCurve σ S μ s` with `4 ≤ |S|`; the relation `pull σ xB = X² · pull σ xA` (true for `ρ` and for its quotients); scalars `p1 ≠ 0, x1, x3` with `C p1 · Xp + P·(C x1 + C x3 X²) = 0`, where `P, Xp` are the pullbacks of `xA, x3`. Conclusion: `False`.

Meaning: the identity says `Xp = P·(x1 + x3 X²)/p1 = (x1/p1)·P + (x3/p1)·pull σ xB`, i.e. the covector `x3 + (x1/p1) xA + (x3/p1) xB` pulls back to zero. That is a line through four labels with nonzero `x3` coefficient, which `line_false` excludes. `pull_comb` and `coeff_eq_zero_of_lin` are the bookkeeping lemmas.

## `conic_false`

```
theorem conic_false [CharP F 2] {σ} {μ s} (h : D.OnCurve σ Finset.univ μ s)
    (hB : pull σ D.xB = X ^ 2 * pull σ D.xA) (hP : pull σ D.xA ≠ 0)
    (hdP : (pull σ D.xA).natDegree ≤ 2) (hdX : (pull σ D.x3).natDegree ≤ 4)
    (hder : derivative (pull σ D.xA * pull σ D.x3) = 0) : False
```

All ten labels must lie on the curve (`Finset.univ`), because the conic condition `D.conicP` quantifies over all ten labels. The scalars `μ t` may be zero.

Proof. Write `P = p0 + p1 X + p2 X²` and `Xp = x0 + x1 X + … + x4 X⁴`. Then `(P Xp)' = p1 Xp + P(x1 + x3 X²)`.
* If `p1 ≠ 0`, `line_of_deriv` applies: the plus diagonal roots of four labels lie on a line.
* If `p1 = 0`, then `P (x1 + x3 X²) = 0` forces `x1 = x3 = 0`. So `P = p0 + p2 X²` and `Xp = x0 + x2 X² + x4 X⁴` are polynomials in `X²`. At a label, `(xA, xB, x3)(r_t) = μ_t (P(s), s² P(s), Xp(s))` with `s = s t`, and the quadratic form
  `x0·xA² + x4·xB² + x2·xA xB + p0·xA x3 + p2·xB x3`
  evaluates to `μ_t² (P² Xp + P·P·Xp) = 0` in characteristic two. `D.conicP` then forces all six coefficients to vanish, in particular `p0 = p2 = 0`, so `P = 0`, contradicting `hP`.

So the plus diagonal-root values `g₊(r_t) = (xA, xB, x3)(r_t)` of all ten labels would lie on a line or on a conic. The conic arises from the parity of `P` and `Xp`. It is excluded by the field `conicP` of `CuspCore`, which says that the projected symmetric span is full (built from `side_no_conic`, see [CuspBridgeConic](CuspBridgeConic.md)).

`conic_false` is used twice: in `resP_top_ne` ([CuspQuarticIdent](CuspQuarticIdent.md)) and in the `Ξ ≠ 0` branch of `normal_form` ([CuspQuarticMain](CuspQuarticMain.md)).

[Written proof](../../proofs/common_factor_quartic_intersection.pdf)
