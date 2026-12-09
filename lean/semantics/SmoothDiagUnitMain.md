# The unit diagonal twist of two smooth paired sides

Modules: `SmoothDiagUnitCount`, `SmoothDiagUnitSetup`, `SmoothDiagUnitMain` (in this order).
[Written proof](../../proofs/smooth_polar_pair_exclusion.pdf)

## Statement

```lean
theorem SmoothPairCore.false_of_diag_unit [CharP F 2] [IsAlgClosed F] (K : SmoothPairCore F)
    (hG : K.G = 1) (t t' : F) (htt : t ≠ t') (h1 : t * t' = 1)
    (hH : K.H = !![t, 0; 0, t']) : False
```

`SmoothPairCore` (module `PairedQuadricSmoothCoreDef`) is the normalized data of two
Hodge-paired smooth sides: the ten common nodes `u τ = p ⊗ q` (rank-one `2 × 2` matrices, any
four independent, split equations `LP`, `LQ`), the action `X ↦ G Xᵀ H` of the pairing on mixed
blocks, the linear map `D` with `D u = r' u + r G uᵀ H` at the nodes (`eigen`), the rank-one
relations `rk1`, `rk2`, and the spread condition. After `exists_normal` one has `G = 1` and `H`
scalar, diagonal, or a Jordan block. This theorem is the case `H = diag(t, t')` with
`det H = t t' = 1` (Pfaffian multiplier `σ² = 1`, so `σ = 1`) and `t ≠ t'` (nonscalar
semisimple). So `H` has eigenvalues `t` and `t' = t⁻¹`. The hypotheses `t ≠ t'`, `t t' = 1` are only
used to get `t ≠ 1`, `t' ≠ 1`, `t' ≠ 0`. `rk1` is not used.

## Proof as formalized

1. `W u = uᵀ H + u` (Lean `Wl`) has entries `(t+1)u₀₀`,
   `u₀₁ + t' u₁₀`, `t u₀₁ + u₁₀`, `(t'+1)u₁₁`. Its left kernel is `ν u = t u₀₁ + u₁₀`, and
   `ν = l ∘ W` with `l = entry₁₀`.
2. `SmoothPairCore.theta` with `σ = 1` gives
   `ν(Du)·(ν(Du) + ν u) = 0` for all rank-one `u`; `bilin_prod_zero` gives `ν ∘ D = ε ν` with
   `ε ∈ {0,1}` (expressed as `ε * ε = ε`).
3. `z = r' + r` satisfies `z² = z` from `rk2`, and
   `D u = z u + r W u` at nodes (`eigen_W`). Hence `(z + ε) ν(u) = 0`, so the nodes with
   `z ≠ ε` lie in the 3-dimensional `ker ν`; by `card_le_of_mem_subspace` there are at most
   three. So at least seven nodes (`Ss`) satisfy `M u = r W u` with `M = D + ε`, and `ν ∘ M = 0`.
4. Möbius reparametrization: pick `c` different from all `r τ` (F is infinite) and put
   `s = 1/(r - c)`. Then the nodes of `Ss` are kernel vectors of the `3 × 4` linear pencil
   `P(s) = s (M - cW) - W`, restricted to the coordinates `00, 01, 11` (the fourth coordinate
   `10` is redundant because both `M` and `W` map into `ker ν`). Coordinates of matrices are
   `vec4 u = (u₀₀, u₀₁, u₁₀, u₁₁)`; rows are `coeffs4` of linear forms.
5. `card_le_six_of_pencil` (abstract, `SmoothDiagUnitCount`): for a `3 × 4` pencil with entries
   of degree `≤ 1`, the Cramer components `v_j(s) = det [P(s); e_j]` (degree `≤ 3`) and
   `f = v₀ v₃ - v₁ v₂` (degree `≤ 6`, "rank-one condition on the Cramer vector"). If `f ≠ 0`,
   `P(w) ≠ 0` for every `w`, and `x_t` are kernel vectors at parameters `s_t` with
   `x₀x₃ = x₁x₂`, any four independent, then there are at most six of them. Multiplicities:
   with `k` points at the same parameter `w`, `k ≤ 3` (else `P(w) = 0`); for `k = 1`,
   `f(w) = 0` because a nonzero kernel vector `x` satisfies `x_j v_i = x_i v_j`
   (`cramer_wedge`, determinant of a matrix killing `x`); for `k ≥ 2`, the span of the `k`
   points intersected with `{x_j = 0}` has dimension `≥ k - 1` and lies in the kernel of
   `[P(w); e_j]`, so `(X - w)^(k-1) ∣ v_j` (`pow_finrank_dvd_det_of_le_ker`) and
   `(X - w)^(2k-2) ∣ f`, with `2k - 2 ≥ k`. Then the product of `(X - w)^k` divides `f`.
6. `f ≠ 0`: at `s = 0` the pencil is `-W`, whose Cramer vector is proportional to the kernel
   vector `(0, t', 1, 0)` of `W` (nondecomposable); `twist_cramer_value` computes
   `f(0) = (t+1)²(t'+1)² t' ≠ 0`.
7. `P(w) ≠ 0`: `w = 0` is impossible since
   `W ≠ 0`; for `w ≠ 0`, `P(w) = 0` forces `W u = 0` (impossible for rank one `u`, as `ker W`
   is spanned by a nondecomposable matrix) or `r τ = c + 1/w` on all of `Ss`. In the second
   case, the spread condition with `X = e₁₀` gives, after applying `ν`,
   `1 = ν(e₁₀) = Σ c_τ r_τ ν(u_τ) = (c + 1/w) ν(Σ c_τ u_τ) = 0`, because `ν(u_τ) = 0` off `Ss`.
8. Hence `|Ss| ≤ 6`, contradicting `|Ss| ≥ 7`.
