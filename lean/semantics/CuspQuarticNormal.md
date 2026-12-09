# From a finite cusp to the normal form (`normal_form_of_cusp`)

Module: [CuspQuarticNormal.lean](../OctonionRank/LowerBound/CuspQuarticNormal.lean). Over `[Field F] [CharP F 2]`, for `D : CuspCore F`. It imports the interface `RegularTenFlatCuspStatement` for `cuspCurve κ τ = (1 + κτ, τ², τ³, τ⁴)`.

## Definitions

* `pullL σ`: the pullback `u ↦ pull σ u` as an `F`-linear map `F⁴ → F[X]`.
* `tanφ a κ`: the linear functional `f ↦ f'(a) − κ f(a)` on `F[X]`. Its kernel is the "tangent condition at `a` with slope `κ`".
* `cuspSec κ a = (1 + κ(X − a), (X − a)², (X − a)³, (X − a)⁴)`. `cuspSec_eval` shows `cuspSec κ a k` evaluated at `z` is `cuspCurve κ (z − a) k`, i.e. the coordinate sections of the written cusp normal form after translating the cusp to `a`.
* `finrank_degreeLT_five`: polynomials of degree `< 5` form a 5-dimensional space.

## `pullL_injective`

If all ten labels lie on `σ` (with any scalars), `pullL σ` is injective: a covector with zero pullback kills all labels, hence is zero by `four`. So the space `E = range (pullL σ)` of pulled-back coordinate functions has dimension four.

## `normal_form_of_cusp`

```
theorem normal_form_of_cusp [CharP F 2] {σ} (hdeg : ∀ k, (σ k).natDegree ≤ 4)
    {μ s} (hμ : ∀ t, μ t ≠ 0) (h : D.OnCurve σ Finset.univ μ s)
    (hs : Function.Injective s) (a κ : F)
    (hcusp : vev (fun k => derivative (σ k)) a = κ • vev σ a) (ha : ∀ t, s t ≠ a) :
    ∃ c κ τ lam, LinearIndependent F c ∧ Function.Injective τ ∧ (∀ t, τ t ≠ 0) ∧
      ∀ t k, dot (c k) (D.r t) = lam t * cuspCurve κ (τ t) k
```

Hypotheses. `σ` is a curve of degree at most four through all ten labels, with nonzero scalars and distinct parameters. `hcusp` says that the derivative vector `σ'(a)` is `κ` times the value `σ(a)`: the curve has a cusp at the finite parameter `a`, with "slope" `κ`. `ha` says no label sits at the cusp. The theorem does not require `σ(a) ≠ 0`, and it does not require `κ ≠ 0`.

Conclusion. Exactly the shape of `RegularTenFlatCuspidalNormalForm` for the columns `D.r`. The covectors `c k` are independent. The new parameters are `τ t = s t − a`, which are distinct and nonzero. The scalars are `lam = μ`, and `c_k · r_t = lam_t · cuspCurve κ (τ_t) k`.

Proof. Let `K` be the polynomials of degree `< 5` in the kernel of `tanφ a κ`.
* `range (pullL σ) ≤ K`, by `hcusp` and `pull_derivative`.
* `K` is a proper subspace (it does not contain `X − a`), so `dim K ≤ 4 = dim range`. Hence `range (pullL σ) = K`.
* Each `cuspSec κ a k` lies in `K`, so it is the pullback of some covector `c k`. Evaluating at the labels gives the formula.
* The `c k` are independent because their pullbacks are: after substituting `X ↦ X + a`, the coefficients of degree 0, 2, 3, 4 separate them.

[Written proof](../../proofs/common_factor_quartic_intersection.pdf)
