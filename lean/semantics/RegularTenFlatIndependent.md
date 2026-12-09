# Independence of the ten projected dyads

Main theorem: `RegularSide.dyad_linearIndependent` (module `RegularTenFlatIndependent`). For a side
`s : RegularSide F` over an algebraically closed field of characteristic two with all factors
nonzero, the ten matrices `s.dyad t = s.x t ⊗ s.y t` are linearly independent.
Equivalently the quadratic image `q(J)` is four-dimensional.
[Written proof](../../proofs/six_label_independence_and_maximal_flats.pdf)

The proof uses the following tools.
* Four-label rule (`RegularSide.dyad_mem_of_four`, `polar_mem_of_four`): a subspace of `4 × 4`
  matrices containing the alternating matrices and four dyads contains all ten. The same holds for
  any subspace containing four polar parts `M + Mᵀ`. This is six-label independence: a coefficient
  vector annihilated by all evaluations `α_t` with four zero entries vanishes (`relation_eq_zero`).
* Cross-pair functional (`cross_pair_false`): independent `λ, μ` with `λ(x_t) μ(y_t) = 0` for all
  ten labels contradict the alternating span, since `M ↦ λᵀ M μ` is nonzero on some alternating
  matrix.
* With dependent dyads the polar span has dimension at most three (`finrank_polarSpan_le_three`).
  At most three labels are squares (`square_card_le_three`), and all labels being squares is
  impossible (`not_all_square`).
The nonsquare polar planes `span{x_t,y_t}` either contain two complementary planes, or pairwise meet.
In the latter case they are concurrent or coplanar (`planes_concurrent_or_coplanar`).
* Complementary (`complementary_canonical_structure`, `complementary_canonical_false`): in
  coordinates where the two planes are the coordinate planes, a degenerate mixed block puts all
  polar parts in two planes of bivectors, at most three labels each. A nondegenerate one puts every
  factor in a plane `⟨(l,0,m r₁₂,m r₁₃),(0,l,m r₀₂,m r₀₃)⟩`. The mixed-block functional
  `M ↦ r₁₃M₂₀+r₀₃M₂₁-r₁₂M₀₃-r₀₂M₁₃` then kills every dyad but not every alternating matrix.
* Coplanar (`coplanar_false_of_card`): a cross pair with `λ` orthogonal to the common hyperplane.
* Concurrent (`conc_low_false_of_card`, `conc_singular_false`, `conc_invertible_false`): with the
  common vector at `e₀`, the projected diagonal `G_t` and the first-row vector `ℓ_t` of the polar part
  satisfy `G_i ℓ_j² = G_j ℓ_i²`. For three-dimensional polar span, `G = Ĝ ℓ` for a linear map `Ĝ`.
  A singular `Ĝ` gives a cross pair. An invertible `Ĝ` makes rescaled `ℓ_t` fixed vectors of
  `f ↦ Ĝ f` against `f ↦ f^[2]`. These have binary coordinates in a basis of fixed vectors
  (`frobenius_fixed_binary`), so at most seven directions occur. Two disjoint pairs of equal
  direction put four polar parts in a plane, contrary to the four-label rule.
The statement is for an arbitrary `RegularSide`. Its only hypotheses are nonzero factors,
characteristic two, and algebraic closure.
