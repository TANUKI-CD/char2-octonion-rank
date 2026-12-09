# Incidence of degree-two and degree-three roots

[Lean source](../OctonionRank/LowerBound/SmallRootIncidence.lean)

Two rank-one row spans containing the same nonzero row coincide. The four-label rank bound then limits the size of the union of their label sets to three. If an overlapping root has independent pairs on one side, it shares at most one label with a span of rank one on that side.

For stars of size two or three the theorem uses these two facts to derive a simple graph with no edge between the two different degrees. If two cubic stars are joined by an edge, the rank-one sides are opposite. The proof uses distinctness of the actual zero sets to rule out parallel edges that would exhaust both stars.

The independent triple lemma expresses a rank test for a finite set of vectors. If the full span had rank at least three, three labels may be selected in succession with each new vector outside the preceding span. The bipartite neighborhood lemma handles two color classes of a simple cubic graph on at most eight vertices. The classes have the same size by counting edges from each side. Each triple from a class is the full neighborhood of some opposite vertex when that class has size three or four.

[Written proof](../../proofs/smooth_six_circuit_two_short_roots.pdf)
