# Global Gale ranks in the low-degree root graph

[Lean source](../OctonionRank/LowerBound/SmallRootGraph.lean)

For roots of degree two and three, the cubic vertices have two colors. Their equal color class sizes count the same edges from opposite sides. Writing $p$ for the size of one color class and $u$ for the number of degree-two vertices, the twenty-four endpoints of the twelve labels give $2u+6p=24$.

The rank on all cubic labels of a specified Gale side is at most two. Choose one nonzero row from each rank-one star on that side. All its other rows are on that line. Any triple of the chosen rows belongs to the span of an opposite star, which has rank two. Since the color class has three or four vertices, the triple condition bounds the entire cubic span by two. The remaining degree-two labels contribute at most one dimension if the cubic labels occur, since there can only be a single triangle left. This contradicts global Gale rank four. The theorem therefore eliminates cubic vertices.

When all vertices have degree two, group labels by their Gale lines on one side. The two endpoints of a given label give three labels on its line, because their stars both have size two and meet in that label alone. There are at most three labels on the line, so those stars give the whole class. On the other Gale side both stars have rank one and share a nonzero row, so the class has rank one there too. These classes form four disjoint groups of three original labels.

[Written proof](../../proofs/smooth_six_circuit_two_short_roots.pdf)
