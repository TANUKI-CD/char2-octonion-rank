# Semisimple twist, nonunit multiplier: split equations and the chart quartic

Modules `PairedQuadricSmoothSS3` and `PairedQuadricSmoothSS3b`.
[Lean source (SS3)](../OctonionRank/LowerBound/PairedQuadricSmoothSS3.lean),
[Lean source (SS3b)](../OctonionRank/LowerBound/PairedQuadricSmoothSS3b.lean)

Setting and notation as in [PairedQuadricSmoothSS2.md](PairedQuadricSmoothSS2.md): `G = 1`,
`H = diag(t, t')`, `σ² = tt'`, `σ ≠ 0, 1`, `q = σ² + σ`, `z_s = r'_s + σ r_s`, and the mixed block
`d₁₁, d₁₂, d₂₁, d₂₂` of `D`.

## Split equations as contractions of `D` (`PairedQuadricSmoothSS3`)

```lean
theorem SmoothPairCore.ss_node_relations ... (ht : t ≠ 0) :
    ∃ ab : F, ∀ s,
      (t' (r' + r t) + c₁) (r' + r t + c₂) u₀₀² = ab (r² + r) u₀₀² ∧
      (t (r' + r t') + c₁') (r' + r t' + c₂') u₁₁² = ab (r² + r) u₁₁²
```

Here `c₁ = t d₁₂ + t' d₂₂`, `c₂ = d₁₁ + d₂₁`, `c₁' = t d₁₁ + t' d₂₁`, `c₂' = d₁₂ + d₂₂`, and
`r, r', u` are evaluated at node `s`.

Meaning. At a node in the chart `u₀₀ ≠ 0` (resp. `u₁₁ ≠ 0`), the parameters `r, r'` satisfy a fixed
quadratic relation. The factors `u₀₀²`, `u₁₁²` make each identity trivially true off its chart, so
the quantifier `∀ s` is harmless.

Proof.
* At a node, the eigen equation gives `(Du)₀₀ = (r' + rt) u₀₀`, `(Du)₁₁ = (r' + rt') u₁₁`, and two
  mixed identities.
* Define two linear maps on 2 × 2 matrices:
  * `L u = (t'(Du)₀₀ + c₁u₀₀, t(Du)₁₁ + c₁'u₁₁)`;
  * `M u = ((Du)₀₀ + c₂u₀₀, (Du)₁₁ + c₂'u₁₁)`.
* `L` satisfies the `P`-split condition and `M` the `Q`-split condition at every node; this is
  checked by explicit certificates.
* By `unique31_nodes` and `unique13_nodes` (module `PairedQuadricSmoothPairDiag`), `L = α LP` and
  `M = β LQ`.
* The rank-one relation `LP₀ LQ₀ = (r² + r) u₀₀²` (field `rk1`) then gives the first identity with
  `ab = αβ`. The `11` entries give the second.

## The chart quartic (`PairedQuadricSmoothSS3b`)

* `chartQuartic t t' σ ab c₁ c₂` is
  `(t'(qX + (t+σ)(X²+X)) + c₁q) · (qX + (t+σ)(X²+X) + c₂q) + ab((X²+X)² + q(X²+X))`.
  It is `q²` times the chart relation after substituting `r = (z² + z)/q` and
  `r' + rt = z + (t + σ) r`.
* `chartQuartic_root`: the node relation together with `z² + z = q r` makes `z = r' + σ r` a root.
* `chartQuartic_ne_zero (hc : t'c₂ + c₁ = t' + σ²)`: the quartic is not the zero polynomial.
  Its coefficients of degree four and one combine to `q σ²(σ + 1)² = 0`, which is impossible. The
  premise `hc` follows from `R1, R2`.
* `chartQuartic_charts (R1 R2 R3)`: the quartics of the two charts (`u₀₀ ≠ 0` and `u₁₁ ≠ 0`, i.e.
  `t ↔ t'` with the mixed indices exchanged) coincide as functions of `z`. The certificate uses all three
  determinant relations.
* Main theorem:

```lean
theorem SmoothPairCore.ss_quartic ... (htt : t ≠ t') :
    ∃ P : F[X], P ≠ 0 ∧ P.natDegree ≤ 4 ∧
      ∀ s, (u s 0 0 ≠ 0 ∨ u s 1 1 ≠ 0) → P.eval (r' s + σ * r s) = 0
```

Meaning: one nonzero polynomial of degree at most four in the parameter `z` vanishes at every node
lying in one of the two charts. So the chart nodes have at most four distinct values of `z`. Nodes
in neither chart are those with `u₀₀ = u₁₁ = 0`, i.e. multiples of `e₀₁` or `e₁₀`.

[Written proof](../../proofs/smooth_polar_pair_exclusion.pdf)
