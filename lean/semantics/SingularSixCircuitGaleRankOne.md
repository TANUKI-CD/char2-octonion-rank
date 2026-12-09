# The cleared Gale comparison matrix has rank one

The labels `ι` are grouped by `g : ι → κ`, and `ell : κ → MvPolynomial (Fin 3) F` are the group forms. `galeClearedMatrix g ell G Fm` is the `τ × η` polynomial matrix with entries `∑ᵢ G t i · Fm i k · ∏_{j ≠ g i} ell j`. This is `Gᵀ D⁻¹ F` multiplied by the product of the distinct group forms, where `D = diag(ell (g i))`. Its entries are homogeneous of degree `|κ| - 1` when the forms are linear (`galeClearedMatrix_isHomogeneous`).

`minors_vanish_of_kernel_codim_le_one` is elementary linear algebra: a matrix whose kernel has codimension at most one has vanishing `2 × 2` minors. `galeClearedMatrix_eval_minors` applies it at every point off the group lines. There the evaluated matrix kills the image of the slice kernel, whose codimension in the Gale column space is at most one. The slice-kernel codimension bound is a premise. `galeClearedMatrix_minors` uses `[Infinite F]` to pass from pointwise vanishing on a nonempty Zariski-open set to vanishing of the polynomial minors.

[Written proof](../../proofs/singular_six_circuit_supports.pdf)
