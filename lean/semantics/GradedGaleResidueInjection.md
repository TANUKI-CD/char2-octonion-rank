# Residue injection in each degree

The groups are given by `g : ι → κ` and the distinct prime linear forms by `ell`. A subspace `U` of degree-`(n+1)` vectors satisfies the cleared relation `∑_j (∏_{i≠j} ell_i) · G_J u_J = 0`. `graded_gale_residue_dimension_bound` shows `dim U ≤ dim(U ∩ divisibility subspace) + ∑_j dim ker G_J · (n+2)`. Here the divisibility subspace consists of the vectors whose group blocks are divisible by their group form, and `n+2` is the dimension of the degree-`(n+1)` forms on a line (`ternary_linear_residue_degree_dimension`). The proof uses `cleared_group_poles_force_local_divisibility`: in the cleared relation, each `ell_j` divides `G_J u_J`. It then uses `finrank_le_finrank_iInf_ker_add_sum`: a finite family of linear maps cuts a space down by at most the sum of their ranks.

`graded_gale_divisibility_kernel_at_most_slice_kernel` assumes the exactness `range B = ker G` and that `U` is killed by `C`. It shows that the divisible part of `U` injects into the kernel of the graded slice map `C ∘ diag(ell) ∘ B` (`groupedHomogeneousMultiplication`).

[Written proof](../../proofs/singular_three_space_gale_poles.pdf)
