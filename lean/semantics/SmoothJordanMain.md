# The Jordan twist of two smooth paired sides

Modules (dependency order): `SmoothJordanTheta`, `SmoothJordanSplit`, `SmoothJordanZero`,
`SmoothJordanPencil`, `SmoothJordanEE`, `SmoothJordanCount`, `SmoothJordanEZ`, `SmoothJordanZE`,
`SmoothJordanMain`.
[Written proof](../../proofs/smooth_polar_pair_exclusion.pdf)

## Statement

```lean
theorem SmoothPairCore.false_of_jordan [CharP F 2] [IsAlgClosed F] (K : SmoothPairCore F)
    (hG : K.G = 1) (σ : F) (hσ : σ ≠ 0) (hH : K.H = !![σ, σ; 0, σ]) : False
```

`SmoothPairCore` (module `PairedQuadricSmoothCoreDef`) is the normalized data of two
Hodge-paired smooth sides. It contains:
- ten nodes `u t` (rank-one `2 × 2` matrices, any four independent);
- square-coefficient maps `LP`, `LQ` that split at the nodes;
- the action `X ↦ G Xᵀ H` of the pairing on mixed blocks;
- the map `D` with `D u_t = r'_t u_t + r_t G u_tᵀ H` (`eigen`);
- the rank-one relations `LP(u)_i LQ(u)_j = (r²+r) u_ij²` (`rk1`) and
  `r'² + r' = det G det H (r² + r)` (`rk2`);
- the spread condition.

`exists_normal` reduces to `G = 1` and `H` scalar, diagonal, or a Jordan block. This theorem is
the Jordan case `H = σ [[1,1],[0,1]]`, i.e. `T X = Xᵀ H` with `H/σ` unipotent. Here `σ² = det H`
is the Pfaffian multiplier. Both `σ = 1` (unit multiplier) and `σ ≠ 1` are covered. The only
premises are the core data, `G = 1`, `σ ≠ 0`, and the shape of `H`.

## Proof as formalized

Notation:
- `e = σ + 1` and `z_t = r'_t + σ r_t`;
- `W u = uᵀ H + σ u = σ [[0, u₀₀+u₀₁+u₁₀], [u₀₁+u₁₀, u₀₁]]` (`jordan_W`; so
  `W = σ A` with `A` nilpotent of rank 3);
- `d_ij = (D e_ij)₀₀` and `m_ij = (D e_ij)₀₁ + (D e_ij)₁₀`.

1. **Orientation** (`jordan_node`, `jordan_z_sq`). At the nodes `D u = z u + r W u`, and
   `z² + z = (σ² + σ) r`. In particular `(D u_t)₀₀ = z_t (u_t)₀₀`.
2. **Θ coefficients** (`jordan_theta`, `jordan_coeffs`). Apply `SmoothPairCore.theta`
   with the left kernel vector `ν = σ·entry₀₀` of `W` and
   `l = entry₀₁ + entry₁₀` (`l ∘ W = ν`). For every rank-one `u` this gives
   `e((Du)₀₁ + (Du)₁₀) u₀₀ + e (Du)₀₀ (u₀₁+u₁₀) + (Du)₀₀² + (Du)₀₀ u₀₀ = 0`.
   Evaluating at the rank-one matrices `e_ij`, `e₀₀+e₀₁`, `e₀₀+e₁₀`, and the all-ones matrix gives:
   - `d₁₁ = 0`;
   - `d₀₁(d₀₁+e) = 0` and `d₁₀(d₁₀+e) = 0`;
   - `e m₀₀ = d₀₀² + d₀₀`;
   - `e(m₀₁ + d₀₀) = d₀₁` and `e(m₁₀ + d₀₀) = d₁₀`;
   - `e(m₁₁ + d₀₁ + d₁₀) = 0`.

   So `d₀₁, d₁₀ ∈ {0, e}`. If `σ = 1` then `e = 0` and both vanish.
3. **Contractions** (`SmoothJordanSplit`). At a node `u = p qᵀ` the forms
   `p^⊥ᵀ (D u) (Hᵀ p)^⊥` (bidegree `(3,1)`) and `q^⊥ᵀ (D u) q^⊥` (bidegree `(1,3)`) vanish.
   They are written as square-coefficient maps `jordanL`, `jordanM`. The nodes are not given
   in the form `p qᵀ`, so the vanishing is proved through the annihilating vector `v` (`vᵀu = 0`),
   resp. `w` (`u w = 0`), exactly as the hypotheses of `unique31_nodes`/`unique13_nodes` require.
   These lemmas then give `jordanL = κ LP` and `jordanM = κ' LQ`.
4. **Case `d₀₁ = d₁₀ = 0`** (`jordan_false_00`; this includes `σ = 1`). Here
   `(z_t + d₀₀)(u_t)₀₀ = 0`. Every node with `z ≠ d₀₀` has `u₀₀ = 0`, so it has a zero first row
   or a zero first column. `left_ker_unique`/`right_ker_unique` allow at most one node of each
   kind. By `spread_W` with `z₀ = d₀₀`, the image of `W` lies in the span of these at most two
   nodes, but it contains three independent matrices.
5. **Case `d₀₁ = d₁₀ = e ≠ 0`** (`jordan_false_ee`).
   - At most one node has `u₀₀ = 0`: it is a multiple of `e₁₁` and has a zero first row.
   - At the nodes, `jordanL(u)₀ = (z + σ + d₀₀) u₀₀` and `jordanM(u)₀ = (z + d₀₀ + 1) u₀₀`, with
     `κ, κ' ≠ 0` (test on `e₀₀`). `rk1(0,0)` and step 1 give a quartic in `z` with leading
     coefficient `κκ'`. So the nodes with `u₀₀ ≠ 0` use at most four parameters.
   - The pencil `B(w) = D + w + (w²+w)/(σ²+σ) W` (`jordanB`) kills every node at its own
     parameter (`jordanB_node`). Also `B(z₀) u = (z₀+z₁)(u + κ W u)` on a node with parameter `z₁`
     (`jordanB_shift`), and `1 + κW` is injective (`jordan_inj`).
   - Suppose three nodes share the parameter `z₀`. They lie on the hyperplane
     `ℓ = (B(z₀)·)₀₀ ≠ 0`, so `B(z₀)` vanishes on `ker ℓ` (`vanish_on_ker`, a dimension count
     using four-node independence). Hence `B(z₀) = ℓ ⊗ Λ`. Two nodes `s ≠ s'` at another
     parameter would give `(1+κW)(ℓ(u_{s'}) u_s + ℓ(u_s) u_{s'}) = 0`, which contradicts
     independence (`jordan_class`).
   - Counting nodes with `u₀₀ ≠ 0`: if some parameter carries three nodes, there are at most
     `3 + 3 = 6` (that class lies in the three-dimensional `ker ℓ`). Otherwise there are at most
     `2 · 4 = 8`. Either way this is fewer than `9`.
6. **Case `d₀₁ = e ≠ 0`, `d₁₀ = 0`** (`jordan_false_e0`).
   - At most one node has `u₀₀ = 0`: it has a zero first row.
   - On the others use affine coordinates `y = u₀₁/u₀₀` and `x = u₁₀/u₀₀` (`affine_coords`).
     Then `z = d₀₀ + e y`, and distinct nodes have distinct `y` (`right_ker_unique` with
     `w = (y, 1)`).
   - The `(0,1)` orientation equation is `α(y) + β(y) x = 0`, with `α` cubic and `β` quadratic,
     both with leading coefficient `e`.
   - `rk1(0,0)` together with `jordanM = κ' LQ` gives `LP₀(û)(1 + e y + e x) = κ'(r² + r)`, where
     `σ r = c₀ + y + e y²`.
   - The abstract lemma `jordan_poly_count` multiplies by `β²` and substitutes `β x = α`. This
     gives a polynomial `Φ(y)` of degree exactly 8: the degree-3 part of `β(1+ey) + eα` cancels,
     and the leading coefficient is `κ' e⁴/σ²`. So there are at most 8 nodes with `u₀₀ ≠ 0`.
7. **Case `d₀₁ = 0`, `d₁₀ = e ≠ 0`** (`jordan_false_0e`). This is the mirror image of step 6. It
   uses the `(1,0)` equation, `jordanL = κ LP`, the parameter `x` (`left_ker_unique`), and the
   factor `σ + e x + e y`.
8. `SmoothPairCore.false_of_jordan` splits into these four cases. When `σ = 1`, only step 4
   applies.
