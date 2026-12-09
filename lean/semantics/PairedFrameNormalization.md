# Normalizing full columns and retaining the labels

`normalize_pair_frame_from_roots` assumes a root for each pair that vanishes exactly on that pair. Every column restriction is nonzero because it survives a root from another pair. The common root within each pair makes the two restrictions proportional, and the root of any different pair separates the two pair directions. The first vector of a pair stays at scale one. The second is multiplied by the nonzero ratio making its restricted form identical to the first one's form.

Nonzero scaling preserves each column span and every independent subset. Consequently all full, singleton-erasure, pair-erasure, and small-independence statements transfer to the normalized columns.

`zorn_normalized_pair_expansion` reindexes the surviving terms by the five pairs. The input hypothesis gives zero for every term with a label outside the chart. The first term in each pair has weight one, and the second gets the inverse of the product of its three scalings. Multiplication by that inverse recovers the original full trilinear summand.

[Written proof](../../proofs/reducible_six_circuit.pdf)
