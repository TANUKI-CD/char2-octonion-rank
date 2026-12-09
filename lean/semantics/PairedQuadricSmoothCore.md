# The core contradiction for paired smooth sides

`SmoothPairCore.false (K : SmoothPairCore F) : False` (`PairedQuadricSmoothSmooth`),
`[CharP F 2] [IsAlgClosed F]`.

Normalization (`PairedQuadricSmoothCoreNormal.exists_normal`): a change of coordinates in both
planes (`SmoothPairCore.transform`) gives `G = 1` and `H` scalar, diagonal with distinct entries,
or a nonscalar Jordan block `σ [[1,1],[0,1]]` (`conj_normal_form`). Write
`W u = uᵀ H + σ u` with `σ² = det H`, `z = r' + σ r`; then `D u + z u = r W u` and
`z² + z = (σ² + σ) r` (`eigen_W`, `z_sq`). Spread lemma (`spread_W`): the image of `W` lies in
the span of the nodes with `z ≠ z₀`, for every `z₀`; constant `z` forces `W = 0`.

Cases.
* Scalar `H = δ I` (`false_of_scalar`, `PairedQuadricSmoothCoreScalar`): the three forms killing
  the alternating line give `(2,2)` identities through the nodes; by `unique22_nodes` and
  evaluations at rank-one matrices, `D ≡ a₀ I` modulo the alternating line, so `z ≡ a₀`.
* Θ-identity (`theta`, `PairedQuadricSmoothCoreBasic`): for a left kernel vector `ν` of `W` lying
  in its row space (`ν = λ W`), `Θ = (σ²+σ)(λDu·νu + νDu·λu) + (νDu)² + νDu·νu` vanishes on all
  rank-one matrices.
* Diagonal, `t t' ≠ 1` (`false_of_diag_nonunit`, modules `PairedQuadricSmoothSS1`–`SS4c`):
  Θ makes the mixed rows of `D` vanish on pure columns; if the mixed block of the pencil
  `(σ²+σ)(D+z) + (z²+z)W` has nonzero determinant, the ten nodes contradict
  `card_le_natDegree_det` (degree ≤ 6); otherwise the mixed block satisfies
  `d₁₁+d₂₂ = 1, t d₁₂ + t' d₂₁ = σ², d₁₁d₂₂ = d₁₂d₂₁`. The split equations equal explicit
  contractions of `D` (`unique31_nodes`, `unique13_nodes`), and the rank-one relations give a
  nonzero quartic in `z` vanishing at all chart nodes (`ss_quartic`; the two charts agree,
  `chartQuartic_charts`). Counting over its roots with the fiber bounds
  (`card_le_three_mixed`, `card_le_two_mixed_pure`, `polar_ne`) gives at most nine nodes.
* Diagonal, `t t' = 1` (`false_of_diag_unit`, helper SmoothDiagUnit) and Jordan block
  (`false_of_jordan`, helper SmoothJordan): see their notes.

[Written proof](../../proofs/smooth_polar_pair_exclusion.pdf)
