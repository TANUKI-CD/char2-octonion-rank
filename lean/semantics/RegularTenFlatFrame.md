# Canonical frame for a regular ten-label flat

Module: `lean/OctonionRank/LowerBound/RegularTenFlatFrame.lean`.

`ZornNoRegularTenFlat F` (in `Statements/ExclusionStatements.lean`) quantifies over every
length-eighteen decomposition `d` of the coordinate Zorn tensor that is six-wise independent in
all three modes (`finrank (labelSpan d.a I) = 6` and the same for `d.b`, `d.c`, for every six-element
`I : Finset (Fin 18)`). It also quantifies over every ten-element label set `T` whose first
coefficients span six dimensions and whose annihilator `labelKernel d.a T` is `ZornPolarRegular`.
Labels are positions in `Fin 18`, so proportional or equal coefficients at different positions
count separately.

`zorn_regular_pencil_idempotent_frame` shows that a polar-regular input space of positive dimension
contains `g.first e₀` and `g.first e₇` for some autotopy `g` (`ZornAutotopy`). The proof picks a null
pair `u,v` with polar one (`zorn_exists_hyperbolic_pair`), extends it to a quad frame inside the
regular orthogonal complement, and transports the standard quad frame `(e₀,e₇,e₁,-e₄)` by
`zorn_autotopy_maps_quad_frame`. Here `e₀ = Pi.single 0 1` and `e₇ = Pi.single 7 1` are the two
split idempotents of the Zorn coordinates.

`Decomposition.regularTenFlatTransport d g` is the transported decomposition. Its coefficients are
`a'_t = a_t ∘ g.first`, `b'_t = b_t ∘ g.second`, and `c'_t = g.output⁻¹ c_t`, as coefficient
vectors. The lemmas `regularTenFlatTransport_finrank_a/b/c` show that every label span keeps its
dimension, because the coefficient pullback by an invertible map is injective.

`ZornRegularTenFlatCanonical d T` records six-wise independence in all modes, `T.card = 10`, the
span condition, and `d.a t 0 = d.a t 7 = 0` for `t ∈ T`, so the ten first coefficients vanish on both
idempotents. With the span condition this says `labelKernel d.a T = span{e₀,e₇}`.
`zorn_no_regular_ten_flat_of_canonical` proves `ZornNoRegularTenFlat F` from the exclusion of all
canonical configurations. The transported decomposition satisfies the canonical hypotheses, since
`g.first e₀, g.first e₇ ∈ labelKernel d.a T`.

[Written proof](../../proofs/six_label_independence_and_maximal_flats.pdf)
