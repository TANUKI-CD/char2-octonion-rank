# The cone node curve as a `NodeCurve`

Module `PairedQuadricConeCurve`. [Lean source](../OctonionRank/LowerBound/PairedQuadricConeCurve.lean)

Setting: `N : ConeNodes F` in a chart where the conclusions of `cone_graph` hold
([PairedQuadricConeGraph.md](PairedQuadricConeGraph.md)): `c_t ≠ 0` for all nodes, `x` injective,
`A(x_t) ≠ 0`, `P10 ≠ 0`.

## Statements

* `pol c = c₀ B + A (c₁ X + c₂ + c₃ X²)`: the restriction of the linear form with coefficient
  vector `c` (in coordinates `(a, b, c, d)`) to the quartic `x ↦ (B, xA, A, x²A)`. In the affine
  chart this is the homogeneous parametrization `[B : A st : A s² : A t²]`. `pol_natDegree`: degree at most four.
* `onC ℓ = pol (j ↦ ℓ(e_j))` for a linear form `ℓ` on `F⁴`.
* `onC_node`: `ℓ(w_t) = (c_t / A(x_t)) · (onC ℓ)(x_t)`. Every node is a nonzero multiple of the
  curve point at its parameter (using `a = B/A` from `node_eq1`).
* `ConeNodes.curve hc hinj hA : NodeCurve F (Fin 4 → F)`: packages the nodes, the parameters
  `x_t`, the scalars `κ_t = c_t / A(x_t) ≠ 0`, and `onC` as an instance of the generic curve
  structure of `PairedQuadricCurveCross` ([PairedQuadricNodes.md](PairedQuadricNodes.md)). The
  degree bound four is the one needed by `NodeCurve.curve_cross`.
* `sum_onC`, `onC_coordLin`: linearity bookkeeping. Combinations of coordinate functionals of a
  map `Λ : F⁴ → F³` restrict to `pol` of the combined coefficient vector.
* `P10_eq_node`: `P10 = v · ∏ₜ (X - x_t)` with `v ≠ 0`. Since `deg P10 ≤ 10` and `P10` vanishes at
  the ten distinct parameters, the quotient is a nonzero constant.

## Meaning

`P10_eq_node` says that `P10` has degree exactly ten and that its roots are the ten node
parameters, all simple. The coordinates are those of the chart, with a general double root `x*`
of `A`.

[Written proof](../../proofs/regular_pencil_paired_quadrics.pdf) · [Written proof](../../proofs/cone_with_common_factor_exclusion.pdf)
