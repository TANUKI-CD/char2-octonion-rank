# A cusp at infinity (`normal_form_of_cusp_infty`)

Module: [CuspQuarticInfinity.lean](../OctonionRank/LowerBound/CuspQuarticInfinity.lean). Over `[Field F] [CharP F 2]`, adding `[Infinite F]` for the main theorem. For `D : CuspCore F`.

The parameters `τ_t` of `CuspCore` are elements of `F`. So the cusp found in `normal_form` ([CuspQuarticMain](CuspQuarticMain.md)) may sit at the point `τ = ∞` of the parameter line. In that case the two top coefficient vectors of the quartic are proportional, `ρ₃ = κ ρ₄`, where `ρⱼ = ((ρ k).coeff j)ₖ`.

## The Möbius substitution

`mobius b σ` has coordinates `∑_{j ≤ 4} (σ k).coeff j · (1 + bX)^j · X^{4−j}`. This is `z⁴ σ(b + 1/z)` with the denominators cleared, for a curve of degree at most four.
* `mobius_natDegree`: still of degree at most four.
* `mobius_eval`: for `z ≠ 0`, `(mobius b σ)(z) = z⁴ σ(b + 1/z)`.
* `mobius_eval_zero`: the value at `z = 0` is the top coefficient vector `σ₄`.
* `mobius_deriv_zero`: the derivative at `z = 0` is `σ₃`. This uses characteristic two: the `j = 4` term contributes `4b σ₄ = 0`, so the result does not depend on `b`.

So the cusp condition at infinity, `σ₃ = κ σ₄`, becomes the finite cusp condition `σ̃'(0) = κ σ̃(0)` for `σ̃ = mobius b σ`, with the same `κ`.

## `normal_form_of_cusp_infty`

Hypotheses: `σ` of degree at most four through all ten labels with nonzero scalars `μ` and injective parameters `s`, and `hcusp : ∀ k, (σ k).coeff 3 = κ * (σ k).coeff 4`. Conclusion: the same normal-form statement as `normal_form_of_cusp` ([CuspQuarticNormal](CuspQuarticNormal.md)).

Proof. Choose `b ∈ F` different from all label parameters (possible because `F` is infinite). The labels lie on `mobius b σ` at the parameters `s'_t = 1/(s_t − b)`, which are nonzero and distinct, with scalars `μ_t (s_t − b)⁴ ≠ 0`. Apply `normal_form_of_cusp` with cusp at `a = 0`. Since `s'_t ≠ 0`, no label is at the cusp. The final parameters are `τ_t = s'_t − 0 = 1/(s_t − b)`.

[Written proof](../../proofs/common_factor_quartic_intersection.pdf)
