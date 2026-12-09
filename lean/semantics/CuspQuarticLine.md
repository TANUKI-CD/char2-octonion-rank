# Labels on a curve, the line exclusion and the split residual

Module: [CuspQuarticLine.lean](../OctonionRank/LowerBound/CuspQuarticLine.lean). It is the first module of the "curve" half of the cusp argument (see [CuspQuarticMain](CuspQuarticMain.md)). It works with an arbitrary `D : CuspCore F` (fields explained in [CuspQuarticCore](CuspQuarticCore.md)), over `[Field F]`, adding `[CharP F 2]` where squares are split. No `IsAlgClosed` is needed here.

## Polynomial helpers

`quad_repr` and `quart_repr` write a polynomial of `natDegree ≤ 2` (resp. `≤ 4`) as the explicit sum of its coefficients. `deriv_quad` and `deriv_quart` compute the derivatives in characteristic two: `(a + bX + cX²)' = b` and `(a + bX + cX² + dX³ + eX⁴)' = b + dX²`. `deriv_sq` says `(p²)' = 0`. These are the only facts about derivatives used later.

## `OnCurve`

`D.OnCurve σ S μ s` means: for every label `t ∈ S`, `D.r t = μ t • vev σ (s t)`. Here `σ : Fin 4 → F[X]` is a vector of polynomials (a parametrized curve in `F⁴`), `s t` is the parameter of label `t`, and `μ t` a scalar. The definition does not require `μ t ≠ 0`; theorems that need it take it as a separate hypothesis. Labels are indexed by `Fin 10`, and `S` selects the labels that are claimed to lie on the curve.

`dot_onCurve` is the basic translation: for `t ∈ S`, `u · r_t = μ t * (pull σ u)(s t)`, where `pull σ u = ∑ₖ uₖ σₖ` is the pullback of the covector `u` (defined in `CuspQuarticCurve`). Every later argument turns a label-level identity into a polynomial identity this way.

## `line_false`

Hypotheses: `OnCurve σ S μ s` with `4 ≤ |S|`, scalars `a, b, c` with `c ≠ 0`, and `pull σ (a xA + b xB + c x3) = 0`. Conclusion: `False`.

Meaning: the covector `a xA + b xB + c x3` vanishes at four labels, so by `D.four` it is zero, which contradicts `D.indepM` (independence of `xA, xB, x3, y3`) because its `x3` coefficient is nonzero. Geometrically, the plus diagonal-root values `(xA, xB, x3)(r_t)` of four labels cannot lie on a line of `ℙ²` that is not the line `x3 = 0`. This is the "line" half of the line-or-conic exclusion. Note that the scalars `μ t` may be zero here; the argument only needs the covector to vanish at the labels.

## The plus split residual

`resP σ = P·L² + Xp·H²` with `P, L, Xp, H` the pullbacks of `xA, l3, x3, lA`. It is the split minor `splitP` (`xA·l3² = x3·lA²` at each label) along the curve. `resP_eval` says that it vanishes at `s t` for every `t ∈ S` with `μ t ≠ 0` (the minor is homogeneous of degree three, so the factor `μ t³` is cancelled).

`deriv_of_split`: if `pull σ lA ≠ 0` and `resP σ = 0` identically, then `(P·Xp)' = 0`. Proof: `P L² = Xp H²`, so differentiating (squares have zero derivative) gives `P' L² = Xp' H²`, and then `(P Xp)' H² = P'·P L² + P·P' L² = 0` in characteristic two.

In words, the wedge vanishes identically along the curve. Only the single minor between the `A` coordinate and the third coordinate is used, because the minors involving `B` are already built into the curve (`pull ρ xB = X² pull ρ xA`, `pull ρ lB = X pull ρ lA`). The consequence `(P·Xp)' = 0` is turned into a contradiction in [CuspQuarticConic](CuspQuarticConic.md) and [CuspQuarticCubic](CuspQuarticCubic.md).

[Written proof](../../proofs/common_factor_quartic_intersection.pdf)
