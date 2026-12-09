# Coordinate cuts and independent projected Gale pairs

[Lean source](../OctonionRank/LowerBound/GaleCoordinateCut.lean)

Let $C$ be a synthesis map on a finite coordinate space. Restricting its domain to tuples zero on $A$ has image equal to the span of the columns outside $A$. This follows by expanding the input in the coordinate basis. Every surviving basis vector belongs to the restricted domain.

For a quartic cut there are twelve total labels, four cut labels, and eight remaining columns of rank six. The coefficient kernel of the map on those eight columns therefore has dimension two. If every six of the eight columns are independent, imposing two further zero coordinates leaves a six-column system with no dependency. The evaluations at any two distinct remaining labels thus jointly separate the two-dimensional kernel. This is exactly the test for independence of their two projected Gale rows.

[Written proof](../../proofs/smooth_six_circuit_two_short_roots.pdf)
