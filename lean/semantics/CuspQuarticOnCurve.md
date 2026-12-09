# All labels lie on the base-point-free quartic `ρ`

Module: [CuspQuarticOnCurve.lean](../OctonionRank/LowerBound/CuspQuarticOnCurve.lean). Over `[Field F] [CharP F 2]`, for `D : CuspCore F` with the hypothesis `hρ : ¬ D.Coincident`. No algebraic closure is needed. Notation as in [CuspQuarticBaseFree](CuspQuarticBaseFree.md).

`D.Coincident` means `cross3 (c1 τ) (c2 τ) (c3 τ) = 0` for every `τ ∈ F`. So `¬ D.Coincident` means that `ρ` is nonzero at some point of `F` (`exists_rho_ne`: some coordinate `ρₖ` is a nonzero polynomial). The coincident case is excluded separately by `CuspCore.coincident_false` (see [CuspQuarticUnconditional](CuspQuarticUnconditional.md)).

## `labels_off_base`

`∀ t, vev D.rho (D.τ t) ≠ 0`: no label parameter is a base point.

Proof by contradiction. Let `B` be the set of labels whose parameter is a base point, `V` the set of these parameters, and `S a` the set of labels with parameter `a`.
* `|S a| ≤ 3`, since `c1(a) ≠ 0` kills all of `S a` (`kill_four`).
* Set `m(a) = 2` if `|S a| = 3` and `m(a) = 1` otherwise. Then `|S a| ≤ 2 m(a)`, and `(X − a)^{m(a)}` divides `ρ` (`sq_dvd_of_three` or simple root).
* `g = ∏_{a ∈ V} (X − a)^{m(a)}` divides `ρ` (the factors are coprime). With `N = deg g`: `1 ≤ N ≤ 4` (`ρ ≢ 0` has degree at most four) and `|B| ≤ 2N`.
* The other labels, at least `10 − 2N` of them, lie on `quo g` of degree at most `4 − N` with nonzero scalars and distinct parameters:
  * `N = 1`: a cubic with at least eight labels, excluded by `cubic_false`;
  * `N = 2`: degree at most two with at least six labels, `low_false`;
  * `N = 3`: degree at most one with at least four labels, `low_false`;
  * `N = 4`: a constant curve with at least two labels, `const_false`.

## Consequences

* `all_on_curve`: there are scalars `μ t ≠ 0` with `D.OnCurve D.rho Finset.univ μ D.τ`, i.e. `r_t = μ_t ρ(τ_t)` for all ten labels.
* `tau_injective`: the ten parameters `τ_t` are distinct. This is not a field of `CuspCore` (the bridge only produces some finite parameter for each label). It is derived here.
* `rho_basefree`: `(∀ a, ρ(a) ≠ 0) ∧ ∃ k, (ρ k).coeff 4 ≠ 0`. A base point `a` outside the labels would make `quo (X − a)` a cubic through all ten labels. If all degree-four coefficients vanished, `ρ` itself would be a cubic through all ten labels. Both are excluded by `cubic_false`. So `ρ` is a quartic without base points over `F`, and the only possible "point at infinity" phenomenon is the cusp at infinity treated in [CuspQuarticInfinity](CuspQuarticInfinity.md).

[Written proof](../../proofs/common_factor_quartic_intersection.pdf)
