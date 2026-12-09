# Quadrics through the nodes of a cone side

Quadrics are represented by bilinear maps `β` on cone coordinates, the quadric being `w ↦ β w w` (every quadratic form arises this way; no symmetry is assumed). `bilin_expand` is the coordinate expansion.

`ConeNodes.qpol β` is the polynomial `β(W(x), W(x))` along the chart quartic `W(x) = (B, xA, A, x²A)` (`qpol_eval`), of degree `≤ 8` (`qpol_natDegree`). `qpol_eq_zero`: in a chart (all nodes finite, distinct parameters), if `β` vanishes at the ten nodes then `qpol β = 0`, because `W(ξ_t) = A(ξ_t) (a_t, ξ_t, 1, ξ_t²)` is proportional to `w_t`.

`vertex_of_chart` / `vertex_of_nodes`: a quadric through the ten nodes vanishes at the vertex `e₀ = (1,0,0,0)`. In a chart this is `qpol β (z) = β(e₀, e₀) B(z)² = 0` at the root `z` of `A`, where the quartic passes through the vertex; `vertex_of_nodes` removes the chart hypothesis using `exists_chart_graph` and `chartInv γ e₀ = e₀`. Geometrically, the rational quartic passes through the cone vertex.

`pencil_of_chart`: in a chart, a quadric through the nodes equals `l (b² + c d) + m (c L₂ + d L₃)`, so the ten nodes lie on exactly the pencil of the cone and the first splitting quadric. Proof: the vertex coefficient vanishes; `B g₂ + A g₄ = 0`; value and derivative at `z` give `g₂ = μ A`; then `g₄ = μ B`, and the coefficients of `g₄` and `B` are compared.

[Written proof](../../proofs/regular_pencil_paired_quadrics.pdf)
