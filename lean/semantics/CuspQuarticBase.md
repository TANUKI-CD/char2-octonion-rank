# Label-level lemmas for the base-point argument

Module: [CuspQuarticBase.lean](../OctonionRank/LowerBound/CuspQuarticBase.lean). Over `[Field F]`, for `D : CuspCore F` ([CuspQuarticCore](CuspQuarticCore.md)). The module docstring describes the whole base-point argument. The module itself contains only the elementary lemmas below. The counting argument is in [CuspQuarticBaseFree](CuspQuarticBaseFree.md) and [CuspQuarticOnCurve](CuspQuarticOnCurve.md).

All statements follow from the field `D.four`: a covector killing four distinct labels `r_t` is zero. In other words, every four of the ten square-root columns are linearly independent, and in `ℙ³` no plane contains four of the points.

* `pair_eq_dot`: the `pair` of `CuspQuarticCross` is the same as `dot`.
* `kill_four`: a nonzero covector cannot vanish on a set of at least four labels.
* `prop_of_kill3`: if `u ≠ 0` and `v` both vanish at the same three labels, then `v = c • u`. Proof: pick a fourth label `t₄`; `u(r_{t₄}) ≠ 0` by `kill_four`, and `u(r_{t₄}) v − v(r_{t₄}) u` kills four labels. This is the statement "three points of `ℙ³` in general position span a plane, and the plane is unique".
* `c1_ne_zero a`: the first parameter covector `c1(a) = xB + a² xA` is never zero, by `indepM`.
* `not_prop`: two distinct labels are not proportional, `r_t ≠ c • r_{t'}`. Proof: a covector killing `r_{t'}` and two further labels would kill four labels. So the ten points of `ℙ³` are distinct. `injOn_of_onCurve` uses this to show that labels on a curve have distinct parameters.
* `div_curve`: if a monic `g` divides every coordinate of `ρ`, then `ρₖ = g · (ρₖ /ₘ g)`.

`prop_of_kill3` and `c1_ne_zero` give `sq_dvd_of_three` (three labels with the same parameter make that parameter a double base point). `kill_four` with `c1_ne_zero` shows that at most three labels share a parameter. Both are used in `labels_off_base`.

[Written proof](../../proofs/common_factor_quartic_intersection.pdf)
