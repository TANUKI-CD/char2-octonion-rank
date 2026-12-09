# Dimension of the join with the local dyad span

[Lean source](../OctonionRank/LowerBound/SliceJoin.lean)

The synthesis map sends a vector of label coefficients to a linear combination of all second-output dyads. It is injective for a minimal decomposition. The first evaluation map is injective for octonion multiplication because contraction against the unit recovers the original input.

The intersection of the slice space and the span of surviving dyads is therefore exactly the synthesis image of first evaluation tuples supported on those surviving labels. Projection onto the erased positions identifies their original input vectors with the kernel of all the erased forms. If the six erased labels span five first forms, that kernel has dimension three. The full dyad span has dimension eighteen, the entire slice space has dimension eight, and the local dyad span has dimension twelve. Their join consequently has dimension seventeen. These dimensions concern the ordinary tensor decomposition, with no passage to border rank.
