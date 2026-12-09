# Polynomial identities along `ρ` (Hodge quadric, residuals, `Ξ`)

Module: [CuspQuarticIdent.lean](../OctonionRank/LowerBound/CuspQuarticIdent.lean). Over `[Field F] [CharP F 2]`, for `D : CuspCore F`. Every main theorem assumes `hρ : ¬ D.Coincident`, so that [CuspQuarticOnCurve](CuspQuarticOnCurve.md) gives `r_t = μ_t ρ(τ_t)` with `μ_t ≠ 0` and distinct `τ_t`.

Notation, as in [CuspQuarticMain](CuspQuarticMain.md): `P, Xp, Yp, H, G, L, M, W` are the pullbacks along `ρ` of `xA, x3, y3, lA, mA, l3, m3, c0`. Because `ρ` is orthogonal to the parameter covectors, `pull ρ xB = X² P`, `pull ρ lB = X H`, and `pull ρ mB = X G` (`CuspQuarticCurve`).

## Helpers

* `natDegree_le_nine_of_coeff`: degree at most ten with zero coefficient of `X¹⁰` means degree at most nine.
* `ten_roots`: a polynomial of degree `< 10` vanishing at the ten distinct parameters is zero.
* `pull_coeff`: the `j`-th coefficient of `pull σ u` is `u · σⱼ`.
* `resM σ = P M² + Yp G²`, the minus split residual (minor `splitM`). `resM_eval` says it vanishes at the label parameters on the curve, like `resP_eval` in [CuspQuarticLine](CuspQuarticLine.md).
* Degree bounds: `rho_P_deg` (`deg P ≤ 2`), `rho_H_deg`, `rho_G_deg` (`≤ 3`), `resP_deg`, `resM_deg` (`≤ 10`).

## Main statements

**`hodge_rho`.** `(α + βX²)·P·Yp + Xp·((α' + β'X²)·P) + W² = 0` as polynomials. This is the field `D.hodge` along `ρ`: since `α xA + β xB` pulls back to `(α + βX²)P`, and similarly for `α', β'`. The polynomial has degree at most eight and vanishes at ten distinct parameters (after dividing by `μ_t² ≠ 0`), so it is zero.

**`res_prop`.** `C(c₋)·R₊ = C(c₊)·R₋`, where `R₊ = resP ρ`, `R₋ = resM ρ`, and `c₊, c₋` are their coefficients of `X¹⁰`. Both residuals have degree at most ten and vanish at the same ten parameters. The combination has zero top coefficient, hence degree at most nine, hence is zero.

**`resP_top_ne`.** `c₊ ≠ 0`. Otherwise `R₊` has degree at most nine and ten roots, so `R₊ ≡ 0`. Then `deriv_of_split` gives `(P·Xp)' = 0`, and `conic_false` ([CuspQuarticConic](CuspQuarticConic.md)) gives the contradiction. In words: the plus side cannot split identically along `ρ`.

**`xi_identity`.** Given square roots `sp² = c₊`, `sm² = c₋`, `sa² = α`, `sb² = β`, `sa2² = α'`, `sb2² = β'` (supplied by the caller; `normal_form` takes them from `IsAlgClosed`), put `ϖ = sa + sb X` and `ϖ' = sa2 + sb2 X`, so that `ϖ² = α + βX²` and `ϖ'² = α' + β'X²` in characteristic two. Then

`(ϖ'·P·(sm L + sp M) + sm·H·W)² = P·Yp·Ξ²`, with `Ξ = sp·ϖ'·G + sm·ϖ·H`.

Derivation: multiply `sm² R₊ = sp² R₋` by `ϖ'² P`, and replace `ϖ'² P Xp` by `ϖ² P Yp + W²` using the Hodge identity. This eliminates `Xp`. The whole computation is one `linear_combination` certificate with a characteristic-two correction term.

`normal_form` splits into the cases `Ξ ≠ 0` (then `(P·Yp)' = 0`, and differentiating `hodge_rho` gives `ϖ'²(P·Xp)' = 0`, excluded by `conic_false`) and `Ξ = 0` (common root of `H` and `G`, the cusp).

[Written proof](../../proofs/common_factor_quartic_intersection.pdf)
