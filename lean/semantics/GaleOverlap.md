# Gale row overlap at quartic vertices

[Lean source](../OctonionRank/LowerBound/GaleOverlap.lean)

For a cut $B$, a projected row is its coset in the quotient by the span of the rows on $B$. If any two rows outside $B$ have independent cosets, a projected span of dimension at most one can use at most one label outside $B$. This proves the one-dimensional overlap bound. When a two-dimensional span shares a nonzero row with $B$, that row lies in the projection kernel and implies the same bound.

The pair test uses the two-dimensional space of dual arguments on which the cut rows vanish. If the two additional evaluations jointly separate this space, their joint map onto $F^2$ is surjective. Evaluating a proposed quotient relation at arguments that map to the two coordinate vectors proves the two cosets independent.

In the adjacency theorem the two Gale spaces may have different ambient types. Each root is assigned a set of original labels and the sum of the two row ranks on that set is its degree. At a quartic cut both ranks are assumed to be two. Positive ranks force a double set to have rank one on each side. A triple has rank at most one on some side. The corresponding overlaps with the quartic have size at least one and two. Distinct quartic sets are assumed unequal. If they overlap, a shared nonzero row forces an overlap of exactly three.

[Written proof](../../proofs/smooth_six_circuit_two_short_roots.pdf)
