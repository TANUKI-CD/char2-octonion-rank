# Zorn input to the abstract Gale assembly

The factorization `zornLeft(W x) = C ∘ diag(α(x)) ∘ B` holds on `W = ⟨e₀,e₁,e₂⟩`. Since `e₆` is the common right annihilator of `W`, a rank-seven `B` kills `e₆`. So `B` is normalized to the seven coordinates other than the sixth (`sevenCoord`, `extSeven`, `galeBm`), and `galeCm` is the matrix of `C`. `gale_pointwise_factorization` and `gale_polynomial_factorization` restate the factorization coordinatewise and symbolically, with `zornSymbolicMatrix` the symbolic left multiplication. `gale_slice_kernel_finrank` says the normalized slice kernel at a nonzero point has dimension three.

The graded slice-kernel formulas required by `gale_degree_assembly` are `gale_second_graded_kernel_dimension` (with `b_g = 5`, via GradedSingularThreeKernel without free coordinate) and `gale_output_graded_kernel_dimension` (with `b_f = 6`, via `transposeGradedKernel`, when `C` has rank eight). `gale_residue_inclusion` proves `ker G_J ≤ range Fm_J` from the factorization by differentiating along the group line. `galeEll` gives the group forms as degree-one polynomials.

[Written proof](../../proofs/singular_six_circuit_supports.pdf)
