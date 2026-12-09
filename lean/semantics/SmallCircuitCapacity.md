# Capacity for two-, three-, and four-label dependencies

A regular four-dimensional input restriction has rank at least fourteen. Consequently at most four of the eighteen labels can vanish on that restriction. `zorn_regular_pair_orthogonal_loses_two_more_labels` starts with a six-dimensional regular complement of a pair of polar pairing one. It selects two actual coefficient labels whose projected normals pair nontrivially and leaves a four-dimensional regular complement. Both labels were active on the six-space, so the selections are distinct from any labels already annihilated there.

`zorn_regular_four_space_killing_polar_zero_pair_and_two_labels` treats an independent pair with zero pairing. It selects two actual normals pairing successively with the pair and with its remaining projected vector. Both new normals are nonzero on the original pair's span. The resulting four-space is regular and annihilates the original pair and the two new labels.

`zorn_first_labels_through_three_independent` applies these constructions to a proposed deficient span on up to three labels. A one-dimensional span requires one additional label to form the initial regular pair and then two more labels. A two-dimensional span uses two additional labels in either polar case. Either would kill at least five labels on a regular four-space. The two output cycles give the result in every mode.

`zorn_four_label_rank_three_normals_polar_zero` takes the four normals and assumes their span has dimension three. A nonzero polar pair would leave a one-dimensional radical in that span. An actual extra label evaluating nontrivially on the radical would again give a regular four-space annihilating five labels. Hence all pairings in the span vanish.

[Written proof](../../proofs/twelve_singular_and_four_circuits.pdf)
