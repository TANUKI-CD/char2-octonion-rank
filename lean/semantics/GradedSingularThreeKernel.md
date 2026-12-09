# Graded kernel of left multiplication on the canonical singular three-space

`singularThreeGradedKernel n free` is the space of 8-tuples of ternary forms of degree `n+1` killed by `zornLeft(X₀e₀ + X₁e₁ + X₂e₂)`. This is the symbolic left multiplication on `W = ⟨e₀,e₁,e₂⟩`. When `free = false` the sixth coordinate (the `e₆` line, the common right annihilator of `W`) is also required to vanish. `singular_three_graded_kernel_dimension` gives `dim + C(n+4,2) = (4 or 3)·C(n+3,2) + C(n+2,2)`, with `4` when `free = true`. The proof splits the kernel into the scalar block (HomogeneousPolynomialDimensions), the exterior block (HomogeneousExteriorKernel), and the free coordinate.

The coefficient spaces carry `Module.Free` and `Module.Finite` instances (import `Mathlib.RingTheory.Finiteness.Prod`).

[Written proof](../../proofs/singular_three_space_gale_poles.pdf)
