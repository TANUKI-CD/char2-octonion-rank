# Rank identities and polarization at a reducible radical

`finrank_composite_through_dual_coannihilator` computes the rank after mapping a linear image and restricting the result to the annihilator of a subspace. It counts the rank lost from the intersection with that subspace. In the radical application the two opposing kernels determine the two visible subspaces of the rank-four slice.

`reducible_radical_rank_count` uses the equality between determinant order and constant ranks, and the bound of twice the comparison rank on the numerator rank. It concludes that at least three labels are exceptional, and that three exceptional labels force comparison rank one. Every rank hypothesis in this theorem is an explicit integer equality or inequality.

`polarized_sandwich_rank_bound` uses three instances of the coefficient identity at two directions and their sum. The supplied coefficient of degree two is additive, and the two cross products through the constant comparison operator are the terms that remain. A nonzero polar pairing identifies their sum with a nonzero scalar times the fixed numerator. Rank subadditivity and the common middle factor give the claimed rank inequality.

`zorn_reducible_frame_regular_direction_triple` supplies directions for this polarization. Under the reducible frame relations the norm on the two hyperbolic coordinates is their product. A scalar `t` distinct from zero and one makes `p+q`, `t • p + t² • q`, and their sum all regular, with nonzero polar pairing between the first two.

[Written proof](../../proofs/null_radical_schur_obstruction.pdf) · [Written proof](../../proofs/reducible_six_circuit.pdf)
