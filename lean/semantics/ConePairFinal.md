# The final polynomial contradiction for two paired cones

`ConeNodes.cone_pair_final` is the algebraic core of the cone + cone exclusion, stated for abstract node data `N : ConeNodes F` of the first side in a ruling chart. Hypotheses: `α₃ ≠ 0`, all nodes finite (`N.w t 2 ≠ 0`), distinct ruling parameters (`N.nx` injective), and `A(z) = 0 → B(z) ≠ 0` — exactly the conclusions of `exists_chart_graph`/`cone_graph`. Further data: scalars `c, y₀₂, y₀₃, y₁₂, y₁₃` with `c (y₀₂ y₁₃ + y₀₃ y₁₂) = 1` (the pairing scalar and the block `Q'` of the pairing matrix, `pairing_block`), constants `e₀, e₁, e₀', e₁'`, and linear forms `k₀, k₁, k₀', k₁'` on cone coordinates (coming from the fixed mixed contribution `E` of the lower alternating generator and from the factorization map `D : W → Mat₂`). For every node `t`, with `ξ = nx t`, `a = na t`, `S = a α₀ + f₀(ξ)`, `T = a α₃ + f₃(ξ)`, `V = (a, ξ, 1, ξ²)`, and `j = c ξ T (ξ e₀ + e₁) + ξ k₀(V) + k₁(V)`, there is `r` with
(i) `r² + r = S T` (rank one of the first dyad),
(ii) `Q₀(ξ) r = T a h(ξ) + j`, where `Q₀ = c(ξ(y₀₂ + ξ y₀₃) + y₁₂ + ξ y₁₃)`, `h = c(ξ y₀₃ + y₁₃)`,
(iii) `ξ j + c (c ξ T (ξ e₀' + e₁') + ξ k₀'(V) + k₁'(V)) = 0`.
Conclusion: `False`.

Here (ii) is the linear equation for the orientation `r` (contraction of the mixed-block equation with `ℓ = (ξ, 1)` on the left and `u` with `ρ·u = 1`, `σ·u = 0` on the right), and (iii) is the identity `ℓ R mᵀ = 0` (contraction with `m ⊥ G p`), written before clearing denominators.

Proof. With `Cc = α₃ f₂ + α₂ f₃`, `N_j = α_j B + A f_j`, one has `T = Cc/A`, `S = N₀/A`, `a = B/A` at nodes (`node_eq1`). `chartPoly k` is `A k(V)` as a polynomial of degree `≤ 4`. (iii) cleared by `A` says the polynomial `X J + c R` (degree `≤ 6`) vanishes at the ten nodes, hence is zero; so `X J = c R` and `deg J ≤ 4`, where `J = A j`. Eliminating `r` from (i), (ii) with the second splitting equation `a² T = L₁ + ξ² S + a ξ` (`node_eq2`, `elim_key`) gives `E(ξ) = 0` for
`E = h² Cc (N₁ + X B) + N₀ Cc W₂ + J² + Q₀ h Cc B + Q₀ J A`, `W₂ = (c (y₀₂ X + y₁₂))² = X² h² + Q₀²`,
of degree `≤ 9` (the degree-ten terms cancel because `X² h² + Q₀²` has degree two). So `E = 0`. Finally `E = A U + α₃ B² M + J²` with `M' = c² det`, and `A' = 0` in characteristic two; differentiating at the double root `z` of `A` gives `α₃ c B(z)² = 0`, contradicting `α₃ ≠ 0`, `c ≠ 0`, `B(z) ≠ 0`.

The proof treats a general `G` with `det G = 1` uniformly: the residue computation reduces to the odd part of `X h² + Q₀ h`, which is `c² det(Q') X`, nonzero for every invertible `G`, including the scalar case. Thus no conjugation of `G` and no second chart are needed. The hypothesis `A(nx t) ≠ 0` of `cone_graph` is not needed here (only multiplications by `A` occur).

[Written proof](../../proofs/cone_polar_pair_exclusion.pdf)
