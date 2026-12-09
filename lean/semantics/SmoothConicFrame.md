# Smooth conic frame

[Lean source](../OctonionRank/LowerBound/SmoothConicFrame.lean)

The first-input space is the eight-dimensional space in Zorn coordinates. In `zorn_exists_smooth_conic_frame`, `hSmooth` says a nonzero null vector in the three-space has a nonzero pairing with some vector of the same space. This is the smoothness test for the projective ternary quadric, since the polar form is the differential of the norm. The resulting two null vectors have mutual polar value one. The remaining orthogonal vector has norm one. The final spanning clause says every vector of the original three-space is in this frame.

In characteristic two, `zornConicParameter p q z (some t)` evaluates the frame at $(t^2,1,t)$ and `none` at $(1,0,0)$. The parameter theorem proves these vectors are nonzero and null and that distinct parameters have nonzero mutual polar form. Conversely, `zorn_null_in_smooth_frame_is_scaled_parameter` expresses any nonzero null vector in the frame as a nonzero scalar multiple of a representative. Scaling by such a scalar preserves which original summands are active.

The derivative statement applies left multiplication by the fixed radical vector `z` to an input in the kernel of left multiplication by a null representative. It returns membership in the image of the latter map, with no choice of coordinates on the opposing factors. In the finite chart the formal derivative of the parameter is $z$ because the derivative of $t^2$ is zero. At infinity the local lift is $p+u^2 q+u z$, again with derivative $z$. The spin calculation proves the image statement at both representatives.

A totally singular subspace inside a smooth three-space has dimension at most one. If it had dimension at least two, two nonproportional null vectors would define two distinct conic parameters. Their polar pairing is nonzero by the frame formula, while total singularity forces it to vanish.

[Written proof](../../proofs/smooth_six_circuit_two_short_roots.pdf)
