# The curve dichotomy for a smooth side paired with a common factor

Module `PairedQuadricCFCurve`. [Lean source](../OctonionRank/LowerBound/PairedQuadricCFCurve.lean)

This is the polynomial heart of the exclusion of a smooth side paired with a common-factor side.
The proof is a residual-covector argument run on the quartic node curve of the smooth side.

## General polynomial lemmas

* `exists_mul_nodePoly x hx W hW`: a polynomial vanishing at ten distinct points `x t` is a
  multiple `(∏ₜ (X - x t)) · V` of the node polynomial. `natDegree_quot_le`: if `deg W ≤ n + 10`
  then `deg V ≤ n`.
* `sq_add_X_mul_sq_eq_zero`: in characteristic two, `S₁² + X S₂² = 0` forces `S₁ = S₂ = 0`
  (degrees of even and odd parts).
* `quad_expand`: a polynomial of degree at most two equals `c₀ + c₁X + c₂X²`.
* `quad3 Q y = Σ Qₖₗ yₖ yₗ`, `vecCross3`, `det3`.
* `exists_conic n₀ n₁ n₂`: for any three vectors of `F³` there is a quadratic form `Q`, not
  identically zero, vanishing on the whole parametrized curve `n₀ + n₁ x + n₂ x²`. If
  `det [n₀, n₁, n₂] = 0`, the curve lies in a plane `ν·y = 0` and `Q = (ν·y)²`. Otherwise
  `Q = (α·y)² - (β·y)(γ·y)` with `α = n₂ × n₀`, `β = n₁ × n₂`, `γ = n₀ × n₁`, and
  `Q(n₁) = det²`.

## The node curve of a smooth side (in a chart)

* `SmoothNodes.onCurve ℓ`: the polynomial `x ↦ ℓ(curveMat x)` for a linear form `ℓ` on 2 × 2
  matrices (`eval_onCurve`). It has degree at most four (`natDegree_onCurve`).
* `node_value`: `ℓ(u t) = κ_t · (onCurve ℓ)(x_t)` with `κ_t = u₀₀ / Φ₁(x_t)`, nonzero by
  `node_scale_ne`.
* `exists_sqrt`: square roots exist in an algebraically closed field.

## Main theorem

```lean
theorem SmoothNodes.cf_dichotomy [CharP F 2] [IsAlgClosed F] (hc : N.IsChart)
    (Λ M : Matrix (Fin 2) (Fin 2) F →ₗ[F] (Fin 3 → F))
    (hrel : ∀ t k l, Λ (u t) k * M (u t) l ^ 2 = Λ (u t) l * M (u t) k ^ 2)
    (hMind : ∀ ν, (∀ t, Σ ν_k M (u t) k = 0) → ν = 0)
    (hΛind : ∀ ν, (∀ t, Σ ν_k Λ (u t) k = 0) → ν = 0) :
    (∃ Θ : (Fin 3 → F) →ₗ[F] (Fin 2 → F), ∀ u, N.LP u = Θ (Λ u)) ∨
    (∃ Q g ρ, (∃ y, quad3 Q y ≠ 0) ∧ (∀ t, quad3 Q (g t) = 0) ∧ ∀ t k, Λ (u t) k = ρ t * g t k ^ 2)
```

Meaning of the inputs. In the application (`PairedQuadricSmoothCFMain`), the common-factor side is
normalized so that its common vector is `e₀`. Its quantities are transported to the smooth side's
`W` by `factor_cross`:
* `Λ` is the projected diagonal `(x_{k+1} y_{k+1})ₖ` of its dyads (`concDiag`), i.e. `g^[2]`;
* `M` is the first row of its polar parts, `(x₀y_{k+1} + x_{k+1}y₀)ₖ` (`concLine`), i.e. `ℓ^[2]`.

`hrel` is the square of `g ∧ ℓ^[2] = 0` at every node:
`(g_k ℓ_l² + g_l ℓ_k²)² = Λ_k M_l² + Λ_l M_k²` in characteristic two, so no square roots are needed.
`hMind` and `hΛind` say the node values of `M` and of `Λ` span `F³`. So each of `g, ℓ` has rank
three on the ten nodes.

Meaning of the output.
* **Alternative (i):** the square-coefficient map `LP` of the smooth side is a linear function of
  `Λ`, identically on all 2 × 2 matrices.
* **Alternative (ii):** the projected diagonals are `ρ_t g_t^[2]` with the `g_t` on a nonzero conic.
  This is refuted on the common-factor side by `cf_conic_false`
  ([PairedQuadricCFSide.md](PairedQuadricCFSide.md)).

## Proof

1. Restrict `Λ, M` to the curve: `Λc_k, Mc_k` of degree at most four.
   `W_kl = Λc_k Mc_l² + Λc_l Mc_k²` has degree at most twelve and vanishes at the ten `x_t`, so
   `W_kl = P · V_kl` with `deg V_kl ≤ 2` and `P = ∏(X - x_t)`.
2. Let `v = (V₁₂, V₂₀, V₀₁)`. The two contractions `Σ Mc_k² v_k = 0` and `Σ Λc_k v_k = 0` hold.
3. Write `v_k = ra_k² + rb_k² X + rc_k² X²`. The first contraction is `S₁² + X S₂² = 0`, so
   `S₂ = Σ rb_k Mc_k = 0`, hence `rb = 0` by `hMind`: `v` is even.
4. If `v ≠ 0`, the second contraction at the nodes is a `(3,1)` relation
   `x² la(u) + lb(u) = 0` with `la = Σ (v_k)₂ Λ_k` and `lb = Σ (v_k)₀ Λ_k`. `unique31`
   ([PairedQuadricSmoothCurve.md](PairedQuadricSmoothCurve.md)) gives `la, lb = κ₀ LP`, with
   `κ₀ ≠ 0` by `hΛind`. So `LP = κ₀⁻¹ (la, lb) = Θ ∘ Λ`.
5. If `v = 0`, then `Λc_k Mc_l² = Λc_l Mc_k²`. With `G = gcd(Mc)` and a Bezout identity
   `Σ s_l Mh_l = 1` for `Mh = Mc / G`, characteristic two gives `(Σ s_l Mh_l)² = Σ s_l² Mh_l²`,
   whence `Λc_k = cc · Mh_k²` with `cc = Σ s_l² Λc_l ≠ 0`. Degrees force `deg Mh_k ≤ 2`, and
   `exists_conic` puts the curve `Mh` on a nonzero conic. Take `g_t = Mh(x_t)` and
   `ρ_t = κ_t cc(x_t)`.

[Written proof](../../proofs/regular_pencil_paired_quadrics.pdf) · [Written proof](../../proofs/cone_with_common_factor_exclusion.pdf)
