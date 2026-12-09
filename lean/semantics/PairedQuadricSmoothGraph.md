# The ten nodes of a smooth side lie on the graph of F

Module `PairedQuadricSmoothGraph`. [Lean source](../OctonionRank/LowerBound/PairedQuadricSmoothGraph.lean)

The objects are the abstract node data `N : SmoothNodes F` ([PairedQuadricNodes.md](PairedQuadricNodes.md)):
ten singular 2 × 2 matrices `u t` (the mixed `P × Q` blocks of the polar parts, `u t = p_t q_tᵀ`),
any four linearly independent, and the square-coefficient maps `LP, LQ` with the split conditions
in annihilator form. The chart conditions `N.IsChart` (module `PairedQuadricSmoothNodes`) are:
`corner` (every `u t 0 0 ≠ 0`, so `p_t = (1, x_t)` and `q_t = (1, y_t)` up to scale), and
`topP`, `topQ` (the `x³`-coefficient of the `(3,1)` equation, resp. the `y³`-coefficient of the
`(1,3)` equation, is not identically zero: no component on the line at infinity). `exists_chart`
shows such coordinates exist after a change of basis in `P` and `Q`.

## Statements

* `false_of_mem_subspace`, `card_le_of_mem_subspace K m`: at most `m < 4` nodes lie in a subspace
  of dimension `m`.
* `nx t = u₁₀/u₀₀`, `ny t = u₀₁/u₀₀` are the affine coordinates, and `u_eq`:
  `u t = u₀₀ · [[1, y], [x, x y]]`, i.e. `p = (1, x)`, `q = (1, y)`.
* `node_f`: `Φ₀(x_t) + y_t Φ₁(x_t) = 0`, where `N.phi j (x) = x² LP(e₀ⱼ + x e₁ⱼ)₀ + LP(e₀ⱼ + x e₁ⱼ)₁`.
  This is the equation `F = p₁² L_{P,0} + p₀² L_{P,1} = 0` at `p = (1, x)`, `q = (1, y)`. It is obtained from `splitP` with the left kernel vector
  `v = (x, 1)` of `u t`.
* `node_g`: `Ψ₀(y_t) + x_t Ψ₁(y_t) = 0`, the `(1,3)` equation `G`, from `splitQ` with the right
  kernel vector `(y, 1)`.
* `node_dist`: equal `(x, y)` implies equal labels (two proportional nodes would violate
  independence).
* `node_vertical`, `node_horizontal`: at most two nodes on a line `x = c` or `y = c` (they lie in a
  two-dimensional space of matrices).
* `node_plane`: at most three nodes on `a + b x + c y + d x y = 0` with `(a,b,c,d) ≠ 0` (kernel of a
  nonzero functional `planeLin`, dimension three). These are the hyperplane sections of the Segre
  quadric.
* `phi_natDegree`, `psi_natDegree`: the four coefficient polynomials have degree at most three.

## Main theorem

```lean
theorem SmoothNodes.graph [CharP F 2] [IsAlgClosed F] (hc : N.IsChart) :
    IsCoprime (N.phi 0) (N.phi 1) ∧ Function.Injective N.nx
```

It is `graph_core` ([PairedQuadricGraphCore.md](PairedQuadricGraphCore.md)) applied to the data
above. Meaning: in the chart, the `(3,1)` divisor `F` is the graph of the rational map
`x ↦ y = Φ₀(x)/Φ₁(x)` of degree three, and the ten nodes have pairwise distinct `x`, hence are ten
distinct points of this graph.

The symmetric statement for `y` is not stated separately; it follows by applying the theorem to
`SmoothNodes.swap` ([PairedQuadricSmoothCF.md](PairedQuadricSmoothCF.md)), which exchanges `P` and `Q`.

[Written proof](../../proofs/regular_pencil_paired_quadrics.pdf) · [Written proof](../../proofs/smooth_polar_pair_exclusion.pdf)
