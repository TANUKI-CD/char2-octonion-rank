# The sum of the off-diagonal spin blocks

[Lean source](../OctonionRank/LowerBound/SpinXi.lean)

The map associated to a spin dyad sends an input spin pair to its evaluation against a single covector times a fixed output spin pair. The sum of its two off-diagonal blocks has image spanned by its two output halves, so has rank at most two. If the rank is exactly two, the two halves are independent and span the image. Vanishing on a copy vector then forces both half evaluations of the input covector to vanish.

If two distinct scalar shifts of one copy operator have rank at most two, their kernels are disjoint and each has dimension at least two. Dimension four forces complementary two-dimensional kernels. The images of the two shifts are the opposite kernels, since each shift acts by a nonzero scalar on that opposite kernel. A third shift at any other scalar acts invertibly on the two summands and has rank four. These are the linear-algebra statements used to obtain the two copy planes from the rank-one points of a proposed extension space.

[Written proof](../../proofs/smooth_six_circuit_two_short_roots.pdf)
