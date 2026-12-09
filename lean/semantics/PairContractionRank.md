# Rank of the five weighted pairs

`pair_coefficient_vectors_span_at_least_three` evaluates five products of two linear forms. Each of three selected coordinates can be kept nonzero while the other two are killed, using one factor for each of the two unwanted coordinates. The hypotheses require nonzero and pairwise nonproportional forms in each factor. The projection of the span onto those three coordinates contains each standard basis vector and has dimension three.

`paired_combinations_rank_le_three_of_contraction` uses a synthesis map from five scalar coefficients to the linear combination of the five weighted pair vectors. The contraction identity says the image of every product evaluation vector lies in the same space of dimension at most one. Modulo this space, the synthesis map has a kernel of dimension at least three and rank at most two. Adding the dimension of the intersection with the output space gives a rank at most three for the span of the weighted pair vectors.

[Written proof](../../proofs/reducible_six_circuit.pdf)
