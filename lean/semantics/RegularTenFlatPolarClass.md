# Polar classification of one side

Main theorem: `RegularSide.polar_classification` (module `RegularTenFlatPolarClass`). Let `s` be a
side with independent dyads and nonzero factors, over an algebraically closed field of
characteristic two. Write `polarSpan`, or `U`, for the span of the polar parts
`x_t yₜᵀ + y_t xₜᵀ`. Then exactly one of the following holds.
1. Every label is a square (`polarPart (s.dyad t) = 0` for all `t`). Then `U = 0`.
2. `finrank U = 3` and some nonzero `a` lies in `span{x_t,y_t}` for every nonsquare label: the
   common-factor type `U = a ∧ k⁴`.
3. `finrank U = 4`, and the Pfaffian `altPf` restricted to `U` is not a product of two linear
   functionals on `U`: the irreducible-Pfaffian type.
The zero polar image (case 1) is excluded only later, by comparison with the other side. The common
vector in case 2 is stated for the nonsquare planes. By `square_unique_of_three` at most one label
is a square in that case. [Written proof](../../proofs/maximal_flat_polar_obstructions.pdf)

Proof structure.
* Dimensions one and two reuse the coplanar and concurrent exclusions of the independence proof.
  These need at most three square labels, which follows from the four-label rule because the
  labels are not all squares.
* Complementary nonsquare planes with `finrank U ≤ 3` give `finrank U = 3` and the nondegenerate
  mixed-block normal form (`complementary_canonical_structure`). The mixed-block functional kills
  every nonsquare dyad. The single square label `t₀`, with factor `ρ`, is handled by
  `complementary_three_false`. If `ρ` lay in a plane of the family the functional would kill all ten
  dyads. Otherwise, in the affine chart `μ` of the conic, the eight or more nonsquare labels other
  than the one at infinity have distinct parameters. Their diagonals are determined up to a multiple
  `κ` of the square diagonal. The two chart equations give `ε A_i(μ) = κ B_i(μ)` with `deg A_i ≤ 3`
  and `B_i` even quadratics. So `A₁B₂ - A₂B₁` has degree at most five and eight roots, hence
  vanishes. Because `ρ` lies in no plane, the `B_i` have no common root, and `κ/ε` is affine linear
  in `μ` (`even_quadratic_quotient`). Four labels then become dependent modulo the alternating
  matrices.
* Pairwise meeting planes are coplanar (excluded) or concurrent (case 2).
* In dimension four, a factorization `altPf = l₁ l₂` on `U` puts each decomposable polar part in
  `ker l₁` or `ker l₂`, each holding at most three labels by the four-label rule. Neither kernel can
  contain `U`, since a space of alternating matrices with vanishing Pfaffian has dimension at most
  three (`finrank_le_three_of_altPf_zero`).
