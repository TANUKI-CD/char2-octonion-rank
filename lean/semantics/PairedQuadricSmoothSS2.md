# Semisimple twist, nonunit multiplier: the determinant relations

Module `PairedQuadricSmoothSS2`. [Lean source](../OctonionRank/LowerBound/PairedQuadricSmoothSS2.lean)

This is the first counting step of `false_of_diag_nonunit` (see
[PairedQuadricSmoothCore.md](PairedQuadricSmoothCore.md) and
[PairedQuadricSmoothSS4c.md](PairedQuadricSmoothSS4c.md)).

## Setting

`K : SmoothPairCore F` ([PairedQuadricSmoothPairCore.md](PairedQuadricSmoothPairCore.md)) in the
normal form `G = 1`, `H = diag(t, t')`, with `σ² = t t'`, `σ ≠ 0, 1` (nonunit multiplier),
`t ≠ 0`, and `t ≠ t'` (nonscalar). Recall:
* the orientation equation `D(u_s) = r'_s u_s + r_s u_sᵀ H`;
* `W u = uᵀ H + σ u`;
* `z_s = r'_s + σ r_s`.

Matrix entries are written with "pure" coordinates `00, 11` and "mixed" coordinates `01, 10`.
`ss_mixed_rows` (module `PairedQuadricSmoothSS1`) has already shown that the mixed rows of `D`
vanish on the pure columns: `D(e₀₀)₀₁ = D(e₀₀)₁₀ = D(e₁₁)₀₁ = D(e₁₁)₁₀ = 0`.

## Statements

* `flat2 u = (u₀₀, u₁₁, u₀₁, u₁₀)`, injective. `indep_flat2`: any at most four flattened nodes are
  linearly independent.
* `D_apply_entries`: `(D u)ᵢⱼ` in terms of the images of the matrix units.
* `z_sq (hG) σ (hσ : det H = σ²) t : z² + z = (σ² + σ) r` for `z = r' + σ r`. It follows from
  `r'² + r' = det G det H (r² + r)`.
* Main theorem:

```lean
theorem SmoothPairCore.ss_det_relations [CharP F 2] [IsAlgClosed F] (hG : K.G = 1) (t t' σ : F)
    (hH : K.H = !![t, 0; 0, t']) (hσ : σ ^ 2 = t * t') (hσ0 : σ ≠ 0) (hσ1 : σ ≠ 1)
    (ht : t ≠ 0) (htt : t ≠ t') :
    d₁₁ + d₂₂ = 1 ∧ t * d₁₂ + t' * d₂₁ = σ ^ 2 ∧ d₁₁ * d₂₂ = d₁₂ * d₂₁
```

where `d₁₁ = D(e₀₁)₀₁`, `d₁₂ = D(e₁₀)₀₁`, `d₂₁ = D(e₀₁)₁₀`, `d₂₂ = D(e₁₀)₁₀`. This is the mixed
block of `D` in the basis `(e₀₁, e₁₀)`, with column index = input.

## Proof

* The quadratic pencil `B̃(z) = (σ² + σ)(D + z) + (z² + z) W`, written in the basis `flat2`, is the
  4 × 4 polynomial matrix `Bt`. Because the mixed rows of `D` vanish on pure columns and `W`
  preserves the pure and mixed subspaces, `Bt` is block upper triangular. Its pure block has
  quadratic diagonal entries and its mixed block entries are `m₀₀, m₀₁, m₁₀, m₁₁`.
* At every node, `B̃(z_s) flat2(u_s) = 0`. This uses `eigen_W` and `z_sq`.
* `det Bt = det(pure block) · det(mixed block)`.
  * The pure determinant has degree exactly four, with leading coefficient `(t + σ)(t' + σ) ≠ 0`;
    `t + σ ≠ 0` follows from `t ≠ t'`.
  * The mixed determinant equals `c₀ + c₁X + c₂X²`. Its terms of degree three and four cancel
    because `σ² = t t'`.
* If `(c₀, c₁, c₂) ≠ 0`, then `det Bt ≠ 0` has degree at most six.
  * `B̃(w)` is nonzero for every `w`. Otherwise every node with `z ≠ w` has zero mixed part, and
    the spread lemma `spread_W` applied to `e₀₁` forces `σ = 0`.
  * `card_le_natDegree_det` (module `PolyMatMult`: each parameter `w` contributes at most
    `nullity ≤` its root multiplicity of nodes, by four-wise independence) then gives `10 ≤ 6`.
* Hence `c₀ = c₁ = c₂ = 0`, which unwinds to the three relations.

[Written proof](../../proofs/smooth_polar_pair_exclusion.pdf)
