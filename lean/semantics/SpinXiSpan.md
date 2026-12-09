# Complementary planes from the spin-block image

`spin_dyad_nonzero_xi_share_two_planes` assumes the span of the off-diagonal block sums of actual dyads has dimension at most two and contains the four-dimensional identity. Every dyad image has rank at most two. The identity lies outside the line of any one dyad image, so two independent dyad images give two distinct rank-at-most-two shifts of one operator by the identity.

The shifts have complementary two-dimensional kernels and opposite ranges. The normalized image of every other dyad with nonzero block sum is one of these two shifts. Its two copy output halves belong to its image, and its two copy evaluations annihilate its kernel. In particular its lower-left block preserves both fixed planes, as stated in the conclusion.

[Written proof](../../proofs/smooth_six_circuit_two_short_roots.pdf)
