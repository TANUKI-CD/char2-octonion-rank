# Counting tools for smooth nodes

Module `PairedQuadricSmoothSS4a`. [Lean source](../OctonionRank/LowerBound/PairedQuadricSmoothSS4a.lean)

All statements are about `N : SmoothNodes F` alone ([PairedQuadricNodes.md](PairedQuadricNodes.md));
no chart is assumed.

## Statements

* `rank_one_param u (hu : det u = 0) : ∃ p q, u = p qᵀ`. A singular 2 × 2 matrix is an outer
  product, so every node is `p_t ⊗ q_t`, a point of the Segre quadric.
* `SmoothNodes.polar_ne (hss : s ≠ s') :
  u₀₀u'₁₁ + u₁₁u'₀₀ + u₀₁u'₁₀ + u₁₀u'₀₁ ≠ 0` for `u = u_s`, `u' = u_s'`.
  * Meaning: distinct nodes are never orthogonal for the polar form of `det`. With `u = p qᵀ`,
    `u' = p' q'ᵀ` the form factors as `(p₀p'₁ + p₁p'₀)(q₀q'₁ + q₁q'₀)`. A zero factor means
    `p ∥ p'` or `q ∥ q'`, i.e. a shared left or right kernel.
  * By `left_ker_unique` and `right_ker_unique` (module `PairedQuadricSmoothCoreBasic`, from the
    graph lemma), this forces `s = s'`.
* `card_le_three_mixed S a b (hab : a ≠ 0 ∨ b ≠ 0) (h : ∀ s ∈ S, a u₀₁ + b u₁₀ = 0) : S.card ≤ 3`:
  nodes on a nonzero hyperplane involving only the mixed coordinates number at most three.
* `card_le_two_mixed_pure`: if in addition the nodes satisfy an equation with nonzero pure part
  (`c u₀₀ + d u₁₁ + e u₀₁ + g u₁₀ = 0` with `(c, d) ≠ 0`), they number at most two. The two
  functionals are independent, so the common kernel has dimension two.

Both cardinality bounds are instances of `card_le_of_mem_subspace` ("any four nodes are
independent", [PairedQuadricSmoothGraph.md](PairedQuadricSmoothGraph.md)).

## Use

These are the fiber bounds of the final count in `false_of_diag_nonunit`
([PairedQuadricSmoothSS4c.md](PairedQuadricSmoothSS4c.md)). Two nodes in the same
two-dimensional kernel would be polar-orthogonal, which `polar_ne` forbids.

[Written proof](../../proofs/smooth_polar_pair_exclusion.pdf)
