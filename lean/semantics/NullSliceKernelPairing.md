# The contraction pairing of a null slice

`zorn_reverse_polarized_composition` in `Algebra.lean` polarizes the identity $L_x L_{\bar{x}}=N(x)I$. Its left side is the sum of the two cross products in the given order, and its right side is the polar pairing of the two first inputs times the identity applied to `t`.

`zorn_kernel_contraction_at_preimage` writes the second input `y` as the conjugate slice applied to `t`. The output functional represented by `z` is assumed to annihilate the original slice image. Applying it to the polarized identity gives the product of the first-mode polar form at `x` and `dot z t`. This proves the claimed factorization for every first argument. `zorn_null_kernel_contraction_factor` provides such a preimage from a vector in the kernel of a nonzero null slice. The vanishing corollary uses `dot z t = 0` to obtain zero full contraction.

[Written proof](../../proofs/reducible_six_circuit.pdf)
