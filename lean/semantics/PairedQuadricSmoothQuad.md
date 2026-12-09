# The Segre quadric is the only quadric through the ten smooth nodes

Module `PairedQuadricSmoothQuad`. [Lean source](../OctonionRank/LowerBound/PairedQuadricSmoothQuad.lean)

## Statements

* `bilin_mat2`: expansion of `Bq u u` in the matrix units, for a bilinear form `Bq` on 2 × 2
  matrices.
* `quad_coprime_zero`: if `Φ₀, Φ₁` are coprime, one has degree exactly three, and
  `Φ₁² K₀ + Φ₁Φ₀ K₁ + Φ₀² K₂ = 0` with all `deg Kᵢ ≤ 2`, then `K₀ = K₁ = K₂ = 0`. Proof by
  divisibility: a cubic dividing a polynomial of degree at most two kills it.
* Main theorem:

```lean
theorem SmoothNodes.unique22 [CharP F 2] [IsAlgClosed F] (hc : N.IsChart)
    (Bq : Matrix (Fin 2) (Fin 2) F →ₗ[F] Matrix (Fin 2) (Fin 2) F →ₗ[F] F)
    (h : ∀ t, Bq (N.u t) (N.u t) = 0) : ∃ ρ : F, ∀ u, Bq u u = ρ * u.det
```

## Meaning

Every quadratic form on the four-dimensional space of 2 × 2 matrices is `u ↦ Bq u u` for some
(not necessarily symmetric) bilinear form `Bq`, also in characteristic two. So the theorem says: a
quadric in `ℙ(W) = ℙ³` through the ten nodes is a multiple of `det`, the Segre quadric `Σ`.
The conclusion holds for all `u`, not only on the nodes. The chart is a premise here; the
chart-free version `unique22_nodes` is in `PairedQuadricSmoothCone` (see
[PairedQuadricPairedSides.md](PairedQuadricPairedSides.md)).

## Proof

Restrict `Bq` to the node curve `curveMat x = (1,x)ᵀ(Φ₁, Φ₀)` of
[PairedQuadricSmoothCurve.md](PairedQuadricSmoothCurve.md). Writing `q = (Φ₁, Φ₀)`, the form is
`Φ₁² K₀ + Φ₁Φ₀ K₁ + Φ₀² K₂` with `Kᵢ` of degree at most two in `x`. This has degree at most eight
and vanishes at the ten distinct `x_t`, so it is zero. `quad_coprime_zero` kills all nine
coefficients of the `Kᵢ`. These linear conditions say exactly that `Bq u u = ρ det u` with
`ρ = Bq(e₀₀, e₁₁) + Bq(e₁₁, e₀₀)`.

The module imports `PairedQuadricCFCurve` only for `node_scale_ne` (`u₀₀ / Φ₁(x_t) ≠ 0`).
`unique22` uses that, `node_on_curve`, and `graph`, and none of the common-factor lemmas.

[Written proof](../../proofs/regular_pencil_paired_quadrics.pdf)
