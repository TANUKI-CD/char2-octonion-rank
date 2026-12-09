# The polynomial core of the cone versus common-factor exclusion

Module `PairedQuadricConeCFCore`. [Lean source](../OctonionRank/LowerBound/PairedQuadricConeCFCore.lean)

The surrounding argument (the theorem `cone_cf_pair_false` in `PairedQuadricConeCF`) is summarized
in [PairedQuadricPairedSides.md](PairedQuadricPairedSides.md).

## Helper statements

* `value_deriv_contra B T g₁ g₂ a₁ a₂ α₀ α₁ α₃ z δ (hb : B(z) ≠ 0) (hδ : δ ≠ 0) (h)`, where `h` is
  `B · (a₁g₁² + a₂g₂² + δ(α₁ + X + α₀X²)) + α₃(X + z)² T = 0`. Conclusion: `False`.
  * Evaluating at `z` makes the bracket vanish at `z`. Differentiating, all squares and
    `(X + z)²` have zero derivative in characteristic two, so the derivative at `z` is
    `B(z)·δ + B'(z)·(bracket at z) = B(z) δ`. Both factors are nonzero.
  * This is a parity obstruction: the odd term cannot be matched by squares, and the derivative
    at the double root of `A` detects it.
* `eq_C_of_X_sq_mul`: if `X² h` has degree at most two then `h` is constant.
* `Cc_eq`: `Cc = α₃ B + A fp₃` (characteristic two).

## Main theorem

```lean
theorem ConeNodes.cf_core [CharP F 2] [IsAlgClosed F] (hα3 : N.α 3 ≠ 0)
    (hAB : ∀ z, N.A.eval z = 0 → N.B.eval z ≠ 0)
    (p q m n mk lk : Fin 4 → F) (v δ : F) (hδ : δ ≠ 0) (P : F[X]) (hP : N.P10 = C v * P)
    (h1 : X ^ 2 * N.pol p + N.pol q = 0) (h2 : N.pol n + X * N.pol m = 0)
    (h3 : N.pol p * N.pol mk ^ 2 + N.pol lk * N.pol m ^ 2 = P * C δ) : False
```

`pol c` is the restriction of a linear form to the cone quartic `(B, XA, A, X²A)`
([PairedQuadricConeCurve.md](PairedQuadricConeCurve.md)).

In `PairedQuadricConeCF`, the theorem is applied to the output of the non-conic branch of
`NodeCurve.curve_cross`, with `Λ` the projected diagonal and `M` the first polar row of the
common-factor side, transported to the cone side's `W`:
* `p = Σ c_l Λ_l`, `q = Σ a_l Λ_l`: then `h1` is relation `(O1)`, `x² (c·Λ) + (a·Λ) = 0` on the
  curve;
* `m = Σ rc_l M_l`, `n = Σ ra_l M_l` with `ra² = a`, `rc² = c`: then `h2` is `(O2)`,
  `(ra + x rc)·M = 0`;
* `mk = M_k`, `lk = Λ_k` for an index `k` with `δ = (c × a)_k ≠ 0`: then `h3` is the `k`-th entry
  of the cross identity `(O3)`;
* `P = ∏(X - x_t)` and `hP` is `P10_eq_node`.

`hα3` and `hAB` come from `exists_chart_graph`.

## Proof

1. Let `z = x*` be the double root, `A = α₃(X + z)²`, `B(z) ≠ 0`.
2. (U1) From `h1` at `z`: `q₀ = p₀ z²`. Dividing by `A` gives `pol p = t Cc + ε A` for scalars
   `t, ε`.
3. (U2) From `h2`: `n₀ = m₀ z` and then `m₀ = 0`, so `pol m = A · gm` is divisible by `A`.
4. Multiply `h3` by `v` and substitute `P10`. Modulo `A²`, the identity becomes
   `B² ((v t mk₀² + δ) Cc + v ε mk₀² A) + A² G = 0`.
   * At `z`, `Cc(z) = α₃ B(z)` gives `v t mk₀² + δ = 0`.
   * Dividing by `A` and evaluating again gives `v ε mk₀² = 0`.
   * Hence `G = 0`.
5. `G = 0` has exactly the shape of `value_deriv_contra`, with the odd term `δ X` coming from the
   `X B A²` term of `P10`. The contradiction is `δ B(z) = 0`.

[Written proof](../../proofs/cone_with_common_factor_exclusion.pdf)
