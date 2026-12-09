# Gale ratios and quotient directions for five pairs

`paired_gale_canonical_combination_rank` takes a column map `C` on ten labels, with a bijective chart `e` grouping them into five pairs. The Gale row `galeEvaluation C.ker j` is evaluation at coordinate `j` on the space of column relations. Both rows on each pair are nonzero and span a line. The theorem obtains a nonzero ratio `r i` so that every relation `x` satisfies `x (e (i,0)) = r i * x (e (i,1))`.

The weighted vector on the first coordinate of each pair and the ordinary vector on the second define an injective map from five coordinates into ten. Every relation lies in its image. Applying `C` to these five coordinate vectors produces the canonical pair combinations. Since the relation space has dimension three, those combinations span a space of dimension two.

`paired_quotient_directions_independent` projects the first column of each pair modulo the canonical span. The second column is proportional to the first in that quotient. The five first-column projections span the image of the rank-seven column space modulo its two-dimensional canonical subspace, so they are independent.

`five_weighted_pair_combinations_at_most_one_mismatch` considers the combination with coefficients `1` and `s i` in each pair. Its quotient projection is the first-column projection multiplied by `1 - s i * r i`. This supplies both the exact criterion for membership in the canonical span and independence of the projected combinations with nonzero multiples. A span of rank at most three permits at most one mismatch, using the nonvanishing and two-vector independence hypotheses.

[Written proof](../../proofs/reducible_six_circuit.pdf)
