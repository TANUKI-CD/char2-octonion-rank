# The cuspidal normal form outside the coincident scroll (`CuspCore.normal_form`)

Modules, in dependency order: `CuspQuarticCurve`, `Line`, `Conic`, `Cubic`, `Base`, `BaseFree`, `OnCurve`, `Normal`, `Infinity`, `Ident`, `Main`.

```
theorem CuspCore.normal_form [CharP F 2] [IsAlgClosed F] (D : CuspCore F) (hρ : ¬ D.Coincident) :
    ∃ (c : Fin 4 → Vec 4 F) (κ : F) (τ lam : Fin 10 → F),
      LinearIndependent F c ∧ Function.Injective τ ∧ (∀ t, τ t ≠ 0) ∧
      ∀ t k, dot (c k) (D.r t) = lam t * cuspCurve κ (τ t) k
```
The conclusion has exactly the shape of `RegularTenFlatCuspidalNormalForm` for the columns `D.r`.

## Mathematical content

This replaces S3.4 and S3.5 (`common_factor_diagonal_obstruction.tex`, `common_factor_quartic_intersection.tex`) by an elementary argument. It does not use the diagonal blocks or the theory of algebraic curves.

1. **Curve** (`Curve`, `OnCurve`). `ρ(X) = cross3(xB + X²xA, lB + X lA, mB + X mA)` is a vector of polynomials of degree ≤ 4. It is orthogonal to the three parameter covectors identically. A label whose parameter is not a base point is a nonzero multiple of `ρ(τ_t)`.
2. **Base points** (`Base`, `BaseFree`, `OnCurve`). Let `v` be a base value of `ρ` carrying labels. If three labels sit at `v`, the three covectors are proportional at `v`, so `(X-v)²` divides `ρ` (`sq_dvd_of_three`). Dividing out these factors leaves a curve of degree ≤ 4 − N carrying at least 10 − 2N labels.
   * N = 1 gives a cubic with ≥ 8 labels. It is excluded by `cubic_false`: the plus residual has degree ≤ 7, so it vanishes identically, and a derivative argument then puts four labels on a line.
   * N ≥ 2 gives a curve of degree ≤ 2 with ≥ 4 labels in a 3-space, or a constant curve.

   A base point off the labels, or degree ≤ 3, is excluded the same way. Hence all labels lie on `ρ`, at distinct parameters, and `ρ` has no base point and degree exactly 4.
3. **Identities** (`Ident`). Write `P, Xp, Yp, H, G, L, M, W` for the pullbacks of `xA, x3, y3, lA, mA, l3, m3, c0`.
   * The Hodge quadric gives `(α+βX²)PYp + Xp(α'+β'X²)P + W² = 0`. It has degree 8 and vanishes at 10 parameters.
   * The residuals `R₊ = PL²+XpH²` and `R₋ = PM²+YpG²` have degree ≤ 10, vanish at the same 10 parameters, and are proportional: `c₋R₊ = c₊R₋`. Here `c₊ ≠ 0`, because otherwise the plus side splits identically, which `conic_false` excludes.
   * Eliminating `Xp` gives `Z² = P·Yp·Ξ²` with `Ξ = s₊ ϖ' G + s₋ ϖ H`.
4. **Cusp** (`Main`).
   * If `Ξ ≠ 0`, differentiation gives `(P·Xp)' = 0`. By `conic_false` the plus diagonal roots of all labels then lie on a line or a conic, which is impossible.
   * If `Ξ = 0`, then `H` and `G` have a common root, possibly at infinity (`common_root`). At a finite common root `a`, the derivative `ρ'(a)` is killed by the three parameter covectors, so `ρ'(a) = κρ(a)` (`cusp_vector`). At infinity, the top coefficients satisfy `ρ₃ = κρ₄`.
5. **Not a label** (`cusp_not_label`). A label at the cusp gives `R₊` a double root. Then `R₊ ≡ 0`, which is excluded.
6. **Normal form** (`Normal`, `Infinity`). The pullbacks are exactly the polynomials `f` of degree ≤ 4 with `f'(a) = κ f(a)`. Equality follows from a dimension count: the pullback map is injective by `four`. This space has basis `1+κ(X−a), (X−a)², (X−a)³, (X−a)⁴`. Pulling back that basis gives `c`, with parameters `τ_t − a ≠ 0`. A cusp at infinity is first moved to `0` by the Möbius substitution `τ = b + 1/z`.

## Per-module notes
[CuspQuarticLine](CuspQuarticLine.md), [CuspQuarticConic](CuspQuarticConic.md), [CuspQuarticCubic](CuspQuarticCubic.md), [CuspQuarticBase](CuspQuarticBase.md), [CuspQuarticBaseFree](CuspQuarticBaseFree.md), [CuspQuarticOnCurve](CuspQuarticOnCurve.md), [CuspQuarticNormal](CuspQuarticNormal.md), [CuspQuarticInfinity](CuspQuarticInfinity.md), [CuspQuarticIdent](CuspQuarticIdent.md).

[Written proof](../../proofs/common_factor_quartic_intersection.pdf)
