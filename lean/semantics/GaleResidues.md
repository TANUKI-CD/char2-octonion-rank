# Weighted Gale residues

[Lean source](../OctonionRank/LowerBound/GaleResidues.lean)

For a conic root, the coordinate projection of the output dependency space is the diagonal image of the coordinate vectors in the input evaluation image supported on the root's zero labels. The input Gale rows annihilate that evaluation image. Expanding the annihilation in the original scalar label coordinates gives a pairing of the two restricted Gale spaces equal to zero with weights the reciprocals of the radical evaluations. Each weight is nonzero, including at infinity.

At a degree-three root with rank one on one side, some evaluation on that side is nonzero on all three labels. Each row is nonzero and the rows lie on the same line. Pairing with this one evaluation gives a relation with three nonzero coefficients among the other three rows. The other side has rank two and therefore cannot have a dependent pair. The cubic theorem states these alternatives for pairs of original labels in the root's zero set.

[Written proof](../../proofs/smooth_six_circuit_two_short_roots.pdf)
