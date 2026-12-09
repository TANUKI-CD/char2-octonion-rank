# Factors of a minimum decomposition

[MinimalConciseness.lean](../OctonionRank/Reductions/MinimalConciseness.lean) relates minimum length to the actual factors of a given decomposition. The hypothesis `tensorRank T = r` means the given length (r) equals the minimum ordinary length. The deletion lemma unconditionally makes a shorter list if a chosen product contributes zero at every coefficient coordinate. It enumerates the original label set with that label erased and checks the resulting tensor coefficients.

`output_factor_mem_of_minimal` assumes the bilinear map of the full tensor being decomposed takes values in a specified output subspace (U). If one factor lies outside (U), a functional vanishing on (U) separates the factor from (U) by double annihilation. Subtracting a multiple of that factor from every output vector makes a projection that fixes the tensor and kills the selected factor. Deleting its term contradicts minimum length. The conclusion holds for every individual output factor.

`second_factor_vanishes_at_common_kernel_of_minimal` assumes a particular second input is in the kernel of the bilinear map for every first input. If a chosen second factor evaluates nonzero there, a linear correction along that common-kernel input can kill the chosen factor on the entire second-input space. It preserves the bilinear map, so one term can again be deleted. The conclusion says each actual second factor vanishes on the common kernel. Both theorems apply over general fields and can be used on a restriction with its own minimum length.

[Written proof](../../proofs/totally_singular_four_space_exclusion.pdf)
