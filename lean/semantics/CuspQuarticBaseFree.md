# Quotient curves and the small-degree exclusions

Module: [CuspQuarticBaseFree.lean](../OctonionRank/LowerBound/CuspQuarticBaseFree.lean). Over `[Field F]` (with `[CharP F 2]` where the parameter relations are used), for `D : CuspCore F`. The module docstring announces the final statements ("no base points, degree four, all labels on `ρ`"). Those are proved in the next module, [CuspQuarticOnCurve](CuspQuarticOnCurve.md). This module provides the tools.

Notation: `ρ = cross3 P1 P2 P3` is the curve of `CuspQuarticCurve`, with `P1 = xB + X² xA`, `P2 = lB + X lA`, `P3 = mB + X mA`. A base point is an `a ∈ F` with `ρ(a) = 0`.

## The quotient by a common divisor

For a monic `g` dividing all four coordinates of `ρ`:
* `quo g := fun k => ρₖ /ₘ g`.
* `pull_quo`: `pull ρ u = g · pull (quo g) u` for every covector `u`.
* `quo_natDegree`: every coordinate of `quo g` has degree at most `4 − deg g`.
* `quo_xB`, `quo_lB`: the parameter relations `pull xB = X² pull xA` and `pull lB = X pull lA` pass to the quotient (cancel the nonzero factor `g`). These are the hypotheses `hB`, `hL` of `cubic_false`.
* `vev_quo`: `ρ(a) = g(a) · (quo g)(a)`.
* `onCurve_quo`: every label in a set `G` whose parameter is not a base point of `ρ` lies on `quo g` with a nonzero scalar. This uses `label_on_curve` (`r_t` is a nonzero multiple of `ρ(τ_t)` when `ρ(τ_t) ≠ 0`) and `g(τ_t) ≠ 0`.

## Small curves

* `injOn_of_onCurve`: labels on any curve with nonzero scalars have distinct parameters, because distinct labels are not proportional (`not_prop`).
* `low_false`: a curve of degree at most two carries at most three labels. A nonzero covector killing the three coefficient vectors of `σ` pulls back to zero, and `form_zero` (four labels) makes it zero. Geometrically, a curve of degree at most two lies in a plane, and no plane contains four labels.
* `const_false`: a constant curve carries at most one label (with nonzero scalars), since two labels on it would be proportional.

## `sq_dvd_of_three`

If three labels have the same parameter `a`, then `(X − a)²` divides every coordinate of `ρ`. Proof: the three parameter covectors `c1(a), c2(a), c3(a)` kill the same three labels, so `c2(a) = λ₂ c1(a)` and `c3(a) = λ₃ c1(a)` (`prop_of_kill3`). Row operations give `ρ = cross3(P1, P2 − λ₂P1, P3 − λ₃P1)`, and the last two rows both vanish at `a`, so each contributes a factor `X − a`.

The proof does not use intersection theory. The count is "one base factor per label parameter, two if it carries three labels". The general bound "at most two labels per factor of `g`" is what `labels_off_base` needs.

[Written proof](../../proofs/common_factor_quartic_intersection.pdf)
