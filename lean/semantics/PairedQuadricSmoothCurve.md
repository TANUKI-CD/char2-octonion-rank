# The quartic node curve and uniqueness of the (3,1) equation

Module `PairedQuadricSmoothCurve`. [Lean source](../OctonionRank/LowerBound/PairedQuadricSmoothCurve.lean)

Setting: `N : SmoothNodes F` with a chart `hc : N.IsChart`, so that `SmoothNodes.graph` holds
([PairedQuadricSmoothGraph.md](PairedQuadricSmoothGraph.md)).

## Definitions

* `cubicOf a b j` for two linear forms `a, b` on 2 × 2 matrices:
  `cubicOf a b j (x) = x² a(e₀ⱼ + x e₁ⱼ) + b(e₀ⱼ + x e₁ⱼ)`. It is the `(3,1)` form
  `p₁² a(p ⊗ q) + p₀² b(p ⊗ q)` at `p = (1, x)`, `q = eⱼ`. By definition `N.phi j` is
  `cubicOf (LP)₀ (LP)₁ j` (`phi_eq_cubicOf`).
* `coordLin L k`: the `k`-th coordinate of a vector-valued linear map.
* `curveMat x = (1, x)ᵀ (Φ₁(x), Φ₀(x))`, entries of degree at most four. It is the graph of `F`
  parametrized by `x`, since `y = Φ₀/Φ₁` on `F` (characteristic two).

## Statements

* `phi1_node_ne`: `Φ₁(x_t) ≠ 0` at every node (otherwise also `Φ₀(x_t) = 0`, against
  coprimality).
* `node_on_curve`: `u t = (u₀₀ / Φ₁(x_t)) • curveMat (x_t)`. Every node is a nonzero multiple of a
  point of the quartic curve.
* `unique31 hc a b (h : ∀ t, x_t² a(u t) + b(u t) = 0)`: there is `κ` with
  `cubicOf a b j = κ · Φⱼ` for `j = 0, 1`.
  * Meaning: a `(3,1)` form vanishing at the ten nodes is a scalar multiple of `F`.
  * The hypothesis is the vanishing written in the chart, `x²·a + b` evaluated at the node matrix
    (any nonzero scaling of `u t` is harmless because the form is linear in `u`).
  * The conclusion is equality of the coefficient polynomials, hence of the forms
    `p₁² a + p₀² b` and `κ F` on all of `ℙ¹ × ℙ¹`, not only at the nodes.

## Proof

On the curve, the form becomes `cubicOf₀ · Φ₁ + cubicOf₁ · Φ₀`, of degree at most six, vanishing
at ten distinct `x_t`; so it is zero. Coprimality of `Φ₀, Φ₁` and the exact degree three of one of
them (`topP`) give proportionality.

The chart-free versions `unique31_nodes`, `unique13_nodes` are in
`PairedQuadricSmoothPairDiag` (see [PairedQuadricPairedSides.md](PairedQuadricPairedSides.md)).

[Written proof](../../proofs/regular_pencil_paired_quadrics.pdf)
