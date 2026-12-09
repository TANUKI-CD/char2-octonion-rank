# Invariant planes in the spin pair

[Lean source](../OctonionRank/LowerBound/SpinInvariantPlanes.lean)

The first result concerns a two-dimensional space in the product of two copies of the same four-dimensional vector space. Invariance under the two coordinate projections and the swap gives, for some nonzero copy vector $u$, both $(u,0)$ and $(0,u)$ in the space. Their span has dimension two, so the space is exactly the product of the same copy line on both sides.

For four groups resolving the identity, the contribution of group $i$ factors through its second evaluation map, its weights at the identity slice, and its output map. The opposing ranks are at most two on every group. Equality in the rank sum forces each contribution to have rank two. Its range is the full group output space, and its kernel is the kernel of that group's second evaluation map. The inverse rank-sum test makes every other group's second evaluations vanish on this output space. Therefore any choice of weights in the same group factors preserves the four output spaces.

[Written proof](../../proofs/smooth_six_circuit_two_short_roots.pdf)
