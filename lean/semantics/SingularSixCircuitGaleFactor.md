# Homogeneous primitive factorization of the cleared Gale matrix

`galeClearedMatrix_exists_ne_zero` shows that the cleared matrix is nonzero when the slice kernel is a proper subspace at some point off the group lines. `galeClearedMatrix_homogeneous_factorization` (with `[Infinite F]`) writes every entry as `h · f t · q k`. Here `h ≠ 0` is homogeneous, the families `f` and `q` are homogeneous with no nonunit common divisor ("primitive"), and the degrees add up to `|κ| - 1`. It combines `galeClearedMatrix_minors` with the owned modules PrimitiveRankOneFactors (rank-one matrices over a UFD) and HomogeneousInitialForms (factors of homogeneous polynomials are homogeneous). No vector-bundle language is used.

[Written proof](../../proofs/singular_three_space_gale_poles.pdf)
