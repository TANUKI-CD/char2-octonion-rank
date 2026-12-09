# The ten nodes of a cone side on its rational quartic

Modules `PairedQuadricConeGraph`, `PairedQuadricConeGraphMain`, and `PairedQuadricConeChart`.
[Lean source (ConeGraph)](../OctonionRank/LowerBound/PairedQuadricConeGraph.lean),
[Lean source (ConeGraphMain)](../OctonionRank/LowerBound/PairedQuadricConeGraphMain.lean),
[Lean source (ConeChart)](../OctonionRank/LowerBound/PairedQuadricConeChart.lean)

## The data

`N : ConeNodes F` ([PairedQuadricNodes.md](PairedQuadricNodes.md)) records the cone coordinates
`w t = (a, b, c, d) = (M₀₁, M₀₂ = M₁₃, M₀₃, M₁₂)` of the ten polar parts, with `b² = cd`, and the
linear map `L` giving the four diagonal entries (square coefficients) of the dyads as functions of
`w`. The fields `N1 : c L₂ + d L₃ = 0` and `N2` are the two splitting equations.

## Definitions (`PairedQuadricConeGraph`)

In the chart `c = 1, b = x, d = x²`:
* `α j = L(e₀)_j`, the coefficient of `a` in `L_j`;
* `fp j = L(e₂)_j + L(e₁)_j X + L(e₃)_j X²`, the restriction of `L_j` to `(0, x, 1, x²)`. So
  `L_j(a, x, 1, x²) = a α_j + fp_j(x)` (`L_point`).
* `A = α₂ + α₃ X²` and `B = fp₂ + X² fp₃`.
* `Cc = α₃ fp₂ + α₂ fp₃`, `Nj j = α_j B + A fp_j`, and the cleared
  second equation `P10 = A² N₁ + X B A² + X² A² N₀ + B² Cc`. This is `A³ (L₁ + x a + x² L₀ + a² L₃)`
  at `a = B/A`, with the top terms combined, so `deg P10 ≤ 10`.
* `nx t = b/c`, `na t = a/c`: affine ruling parameter and `a`-coordinate of a chart node.

Node identities: `node_point` (`w t = c_t · (na, nx, 1, nx²)` when `c_t ≠ 0`, by `b² = cd`),
`node_eq1` (`A(x)·a + B(x) = 0`, from `N1`), `node_eq2` (the second equation, from `N2`), and
`P10_node` (`P10(x_t) = 0` when `c_t ≠ 0` and `A(x_t) ≠ 0`).

## Counting tools (`PairedQuadricConeGraphMain`)

* `card_ruling`: at most two chart nodes on one ruling `x = ρ` (they lie in `⟨e₀, (0, ρ, 1, ρ²)⟩`).
* `card_vertex`: at most one node at the vertex `c = d = 0` (then `b = 0`, so `w ∝ e₀`).
* `vertex_alpha`: a vertex node forces `α₂ = α₃ = 0`. This follows from the field `vertex` of
  `ConeNodes`.
* `node_dist`: two chart nodes with the same `x` and the same `a` coincide.
* `A_eq`: `A = α₃ (X + x*)²` when `α₃ x*² = α₂`. Degree bounds for `A, B, Cc, Nj, P10`.

## Main theorem (`PairedQuadricConeGraphMain`)

```lean
theorem ConeNodes.cone_graph [CharP F 2] [IsAlgClosed F]
    (hchart : ∀ t, w t 2 ≠ 0 ∨ (w t 2 = 0 ∧ w t 3 = 0))
    (hα : (α 2 = 0 ∧ α 3 = 0) ∨ α 3 ≠ 0) :
    α 3 ≠ 0 ∧ (∀ t, w t 2 ≠ 0) ∧ Function.Injective nx ∧
      (∀ t, A.eval (nx t) ≠ 0) ∧ (∀ z, A.eval z = 0 → B.eval z ≠ 0) ∧ P10 ≠ 0
```

Premises: every node is a chart node or the vertex, i.e. no node on the ruling at infinity
(`hchart`); and the double root of `A` is finite unless `A ≡ 0` (`hα`).

Conclusions:
* `A ≢ 0` with finite double root;
* no vertex node;
* the ten ruling parameters are distinct;
* no node on the exceptional ruling `A = 0`;
* `A, B` have no common root (`A` has the single root `x*`), i.e. `A, B` are coprime;
* `P10 ≠ 0`.

Hence the nodes are ten distinct points `κ_t (B, xA, A, x²A)(x_t)` of the rational quartic, at the
roots of `P10`.

Proof.
* `A ≡ 0` (case `α₂ = α₃ = 0`): `B ≢ 0`, by `nondeg` (else `L₂ = λ d`, `L₃ = λ c`). Chart nodes sit
  on the at most four roots of `B`, two per ruling, plus at most one vertex node, so at most `9`.
* `α₃ ≠ 0`: no vertex node (`vertex_alpha`). If `B(x*) = 0`, there are two subcases.
  * `(X + x*)² | B`: the off-exceptional nodes have `a = Q(x)/α₃` with `deg Q ≤ 2`, so they lie in
    a three-dimensional subspace. That gives at most `3 + 2` nodes.
  * `B` has a simple root at `x*`: `P10 = (X + x*)³ K` with `K(x*) ≠ 0` and `deg K ≤ 7`, so at most
    `7 + 2` nodes.
* Otherwise `B(x*) ≠ 0`. Then `A(x_t) ≠ 0`, `a = B/A` makes `x` injective, and `P10(x*) = α₃ B(x*)³ ≠ 0`.

## Chart choice (`PairedQuadricConeChart`)

* `transform_alpha`: under the ruling change `ConeNodes.transform γ`, which is
  `w ↦ (a, b + γc, d + γ²c, c)` (module `PairedQuadricConeNodes`), the new vertex coefficients are
  `(γ²α₀ + α₁ + γ, α₀, α₃, α₂ + γ²α₃)`.
* `exists_chart_graph : ∃ γ, (N.transform γ)` satisfies all six conclusions of `cone_graph`. Choose
  `γ` (the field is infinite) different from every `√(d_t/c_t)` and from `√(α₂/α₃)`. This makes
  every non-vertex node and the exceptional ruling finite. Used by `PairedQuadricConeCF` and the cone-pair
  modules (`ConePairMain`, `ConePairPencil`).

## Use

The smooth–cone exclusion (`PairedQuadricSmoothCone`) uses only the uniqueness of the smooth side's
quadric and `nondeg`.

[Written proof](../../proofs/regular_pencil_paired_quadrics.pdf)
