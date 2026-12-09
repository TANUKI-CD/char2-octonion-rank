# Pencil bounds for local kernels

Fix local labels `J` vanishing on two minor-independent points `x₁, x₂` of `W`. `zorn_local_kernel_product_zero` and `zorn_local_kernel_contraction_zero` show that second inputs, respectively output covectors, killed by the other local labels annihilate all products with `W x₁` and `W x₂`. Labels outside the support of `W` are inactive on `W` and contribute nothing. `zorn_local_pencil_kernels` (with `[Infinite F]`) concludes `k_b(L\J) ≤ 2` with these second inputs in the scalar-pairing coordinates, and `k_c(L\J) ≤ 2` with these covectors in the vector coordinates. It uses `zorn_null_pencil_geometry` (QuarticConic): the common right kernel of a null pencil is two-dimensional and the pencil image has dimension six. `dotAnnihilator` and `finrank_dotAnnihilator` are the coordinate annihilator of a subspace and its dimension.

[Written proof](../../proofs/singular_six_circuit_supports.pdf)
