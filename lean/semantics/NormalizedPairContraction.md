# Contradiction for the normalized octonion pairs

`ZornNormalizedPairFrame` keeps ten full octonion vectors in five pairs. Its rank hypotheses apply to the unrestricted factor vectors. Its evaluation hypotheses apply to their restrictions to the specified pencil under the norm polar form. This distinction matters because the full column rank is seven and the restriction takes values in a two-dimensional dual.

`zorn_normalized_pair_contraction_impossible` assumes the paired expansion whenever any of the three inputs lies on its pencil. The remaining eight labels give zero on that restriction. Each `hA`, `hB`, and `hC` identity expresses the indicated contraction as a scalar multiple of the polar form against the corresponding null input. `hA0` and `hDiag` are the nonzero first-mode pairing and its diagonal tests.

The normalized expansion and first pairing force every pair weight to be one. Each of the three contractions then gives a bound of three for the rank of the pair sums in its mode, which the pair relations sharpen to rank two. On each polar complement of a pair-sum space the two columns have equal evaluation. In combination with a pencil restriction the five pairs cancel. The resulting three vanishing identities give zero full contraction between the opposing pencils, contradicting `hA0`.

[Written proof](../../proofs/reducible_six_circuit.pdf)
