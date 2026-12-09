# Generic kernels of the canonical singular three-space

The common nonzero locus of finitely many nonzero linear forms spans the ambient space. The proof first chooses a point on that locus and then moves in an arbitrary direction. Only finitely many parameters make any evaluation zero, so the span contains the chosen direction.

`canonical_singular_three_generic_right_kernel_span` uses the three summands of the canonical Zorn restriction. The missing input line belongs to every kernel. The moving exterior input lines span the three-dimensional exterior input block, since the generic parameters span the whole three-space. The scalar kernels also span their three-dimensional block because two nonproportional scalar evaluations have distinct kernels. These vectors fill the seven-dimensional coordinate hyperplane omitting the vector-summand scalar.

`singularThreeRightToOutputKernel` is an explicit invertible permutation with signs that takes each right-kernel vector to an output covector annihilating the same slice. Its coordinate identity transports the seven-dimensional span bound to the generic output kernels.

[Written proof](../../proofs/twelve_singular_and_four_circuits.pdf)
