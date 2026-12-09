# Actual Gale ranks and adjacency at degree four

[Lean source](../OctonionRank/LowerBound/QuarticConic.lean)

At a root whose local zero set has four labels, exactly eight original summands are active. The opposing coefficient spans on those original labels have rank six. The full local output map has rank eight by the invertible radical slice. The coordinate-cut identity thus gives output Gale rank $6+4-8=2$. The simple-root Gale rank sum gives input Gale rank two.

A nonempty zero set cannot occur at two distinct conic points. The two null representatives then have the same active set, of size at most eleven. Their sum is regular since their polar pairing is nonzero. Its support is contained in the common set, so both opposing spans on it must have rank eight. The null slice on the common set bounds their rank sum by at most $4+11=15$.

The kernel of either rank-six opposing family on the active eight is a totally singular two-dimensional subspace. If six of those factors were dependent, the five-wise hypothesis would make them a six-label circuit with a three-dimensional kernel. This kernel would contain the same singular two-space. A smooth three-space cannot contain such a subspace because distinct projective null points have nonzero polar pairing. The theorem uses the smoothness classification of the six-label circuits as an explicit premise. Reindexing the eight surviving labels and each six-element subset preserves their spans and their independence. The coordinate cut tests therefore apply to every pair of surviving labels in the input and output Gale quotients.

[Written proof](../../proofs/smooth_six_circuit_two_short_roots.pdf)
