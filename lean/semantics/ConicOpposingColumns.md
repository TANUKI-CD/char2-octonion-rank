# Opposing columns in the actual term coordinates

[Lean source](../OctonionRank/LowerBound/ConicOpposingColumns.lean)

The map from scalar tuples to their dual uses the standard basis of the twelve label positions. The functional corresponding to a tuple evaluates on the single-coordinate basis vector at position $i$ as the original coefficient at $i$. Its application to a coordinate basis vector gives the corresponding evaluation functional.

The synthesis map for the input factors has column $b_i$ in its linear-functional interpretation. Its kernel is carried by coordinate duality onto the annihilator of the image of the input evaluation map. The equivalence preserves every individual coefficient evaluation. It therefore identifies the kernels of the coordinate-cut maps and transports the separation test for two evaluations to the original input Gale rows. The dot product used in this step is the coordinate pairing on label tuples.

[Written proof](../../proofs/smooth_six_circuit_two_short_roots.pdf)
