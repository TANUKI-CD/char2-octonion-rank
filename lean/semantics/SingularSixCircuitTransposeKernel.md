# Graded kernel of the transposed left multiplication

`transposeGradedKernel n` is the space of 8-tuples of degree-`(n+1)` ternary forms killed by the transpose of the symbolic left multiplication on `W = ⟨e₀,e₁,e₂⟩`. `transpose_graded_kernel_dimension` computes its dimension: `dim + C(n+4,2) = 4 C(n+3,2) + C(n+2,2)`. The last coordinate is free (the output covector `z₇` annihilates all products with `W`). It is the graded counterpart of the bundle `Ω¹ ⊕ O(-2) ⊕ O(-1)`. It feeds `gale_output_graded_kernel_dimension`.

[Written proof](../../proofs/singular_three_space_gale_poles.pdf)
