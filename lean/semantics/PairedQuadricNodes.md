# Abstract node data of the paired-quadric arguments

* `SmoothNodes F` (`PairedQuadricSmoothNodes`): ten `2 × 2` matrices `u t` with `det = 0`, any four
  linearly independent (`indep`, stated with finite sums), and two linear maps `LP, LQ` to `F²`
  satisfying the split conditions: if `v ᵥ* u t = 0` then `v₀² LP(u t)₀ + v₁² LP(u t)₁ = 0`, and
  if `u t *ᵥ w = 0` then `w₀² LQ(u t)₀ + w₁² LQ(u t)₁ = 0`; `LP, LQ ≠ 0`. These
  conditions say that the lifted quadric at `p ⊗ q` splits iff `p₁² L_{P,0} + p₀² L_{P,1} = 0`
  and `q₁² L_{Q,0} + q₀² L_{Q,1} = 0`. They are stated with annihilating vectors so that they are
  covariant under `SmoothNodes.transform`. `exists_chart` chooses
  coordinates (`IsChart`) and `graph` proves the ten nodes are the graph points of a coprime cubic
  pair with distinct abscissae (the reduced complete intersection of `F` and `G`).
* `ConeNodes F` (`PairedQuadricConeNodes`): cone coordinates `w t = (a,b,c,d)` with `b² = cd`, a
  linear map `L` (the dyad diagonal), node identities `N1, N2, N3`, the vertex condition, and
  `nondeg` (no `λ` with `L u₂ = λ u₃, L u₃ = λ u₂` for all `u`). `exists_chart_graph` gives a
  ruling chart in which the nodes are `κ_t (B, xA, A, x²A)(x_t)` with distinct `x_t`, roots of
  `P10 ≠ 0`.
* `NodeCurve F V` (`PairedQuadricCurveCross`): a quartic curve `onC` through ten nodes with distinct
  parameters; `curve_cross` is the generic cross dichotomy for a common-factor partner (conic
  alternative, or the linear relations `(O1), (O2)` with `vecCross3 c a k ≠ 0` and the cross identity
  `(O3)`).

These structures describe ten selected nodes on the polar quadric. Each field is derived from `RegularSide` data in `SmoothSide.nodes`,
`ConeSide.nodes`, `ConeNodes.curve`.
