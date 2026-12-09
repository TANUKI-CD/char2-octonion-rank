# Chart-free curve dichotomy and the exchange of planes

Module `PairedQuadricSmoothCF`. [Lean source](../OctonionRank/LowerBound/PairedQuadricSmoothCF.lean)

## Statements

* `transposeLin`: transposition of 2 × 2 matrices as a linear map.
* `SmoothNodes.swap N`: the node data with `u t ↦ (u t)ᵀ`, `LP ↦ LQ ∘ transpose`, and
  `LQ ↦ LP ∘ transpose`. All axioms are transported: `splitP` of the swap is `splitQ` of `N` and
  conversely. Meaning: exchanging the roles of the planes `P` and `Q` (the two rulings of the Segre
  quadric). It lets every statement about `LP` and the `(3,1)` equation be applied to `LQ` and the
  `(1,3)` equation.
* Main theorem:

```lean
theorem SmoothNodes.cf_dichotomy_nodes [CharP F 2] [IsAlgClosed F]
    (Λ M : Matrix (Fin 2) (Fin 2) F →ₗ[F] (Fin 3 → F)) (hrel) (hMind) (hΛind) :
    (∃ Θ : (Fin 3 → F) →ₗ[F] (Fin 2 → F), ∀ t, N.LP (N.u t) = Θ (Λ (N.u t))) ∨
    (∃ Q g ρ, (∃ y, quad3 Q y ≠ 0) ∧ (∀ t, quad3 Q (g t) = 0) ∧ ∀ t k, Λ (N.u t) k = ρ t * g t k ^ 2)
```

The hypotheses are those of `cf_dichotomy` ([PairedQuadricCFCurve.md](PairedQuadricCFCurve.md)),
but no chart is assumed. The proof chooses chart coordinates with `exists_chart` (a change of basis
`A, B` in `P, Q`, `SmoothNodes.transform`), applies `cf_dichotomy` to the transformed data with
`Λ, M` precomposed by the inverse block map, and transports back. `LP` transforms by the
entrywise-squared matrix `sqMat A`, which is invertible (`det (sqMat A) = (det A)²`). Hence the new
`Θ` is `(sqMat A)⁻¹ ∘ Θ`.

The conclusion in alternative (i) is weaker than in `cf_dichotomy`: the factorization
`LP = Θ ∘ Λ` is asserted only at the ten nodes. That is all `PairedQuadricSmoothCFMain` uses.

## Use

`PairedQuadricSmoothCFMain.smooth_cf_pair_false` applies `cf_dichotomy_nodes` to `N` (giving `LP`
through `Λ`) and to `N.swap` (giving `LQ` through `Λ`), refutes the conic alternative with
`cf_conic_false`, and concludes with `smooth_cf_final` ([PairedQuadricCFSide.md](PairedQuadricCFSide.md)).
The full theorem is summarized in [PairedQuadricPairedSides.md](PairedQuadricPairedSides.md).
[Written proof](../../proofs/regular_pencil_paired_quadrics.pdf)
