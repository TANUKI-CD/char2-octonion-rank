# Reduction of two paired smooth sides to the core data

`RegularSide.smooth_pair_core (hp : HodgePaired s₁ s₂) (h₁ : s₁.SmoothSide) (h₂ : s₂.SmoothSide) :
Nonempty (SmoothPairCore F)` (`PairedQuadricSmoothPairCore`), for `[CharP F 2] [IsAlgClosed F]`.

`SmoothPairCore F` (`PairedQuadricSmoothCoreDef`) bundles: smooth node data `N : SmoothNodes F`;
invertible `G H : Matrix (Fin 2) (Fin 2) F` (the pairing acts on mixed blocks of alternating
matrices by `X ↦ G Xᵀ H`, exchanging the rulings); a linear map `D` on `2 × 2` matrices and
scalars `r t, r' t` (cross coefficients of the two dyads at node `t`) with the orientation
equation `D (u t) = r' t • u t + r t • (G (u t)ᵀ H)`; the rank-one relations
`LP(u)ᵢ LQ(u)ⱼ = (r² + r) uᵢⱼ²` and `r'² + r' = det G det H (r² + r)`; and the spread condition
`∀ X, ∃ c, Σ c u = 0 ∧ Σ c r u = X` (mixed blocks of alternating matrices cover all matrices).

Steps: `exists_common_nodes` (`PairedQuadricSmoothPairNodes`: the map between the
mixed blocks is a `det`-similitude by `unique22_nodes`, hence `X ↦ A X B` or `A Xᵀ B` by
`det_similitude_preserver`, removed by a block congruence of the second side);
`pure_proportional` (`PairedQuadricSmoothPairDiag`: diagonals and pure entries proportional by
`μ, ν`); `smooth_pair_cross` (`PairedQuadricSmoothPairHodge`: linear transfer shows the Hodge
congruence matrix is block antidiagonal, giving `G, H` with `det G det H = μν`); `cross_coeff`
and the factorization of the relation map give `D`.

[Written proof](../../proofs/smooth_polar_pair_exclusion.pdf)
