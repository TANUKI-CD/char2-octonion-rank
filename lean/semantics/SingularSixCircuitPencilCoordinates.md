# Coordinates of kernels on a pencil of the canonical three-space

`MinorIndependent x y` says that some `2 × 2` minor of the coordinate vectors `x, y ∈ F³` is nonzero, so the points `W x, W y` of `W = ⟨e₀,e₁,e₂⟩` span a pencil. Take a second input `y` with `zorn (W x₁) y = zorn (W x₂) y = 0`. Then `zorn_pencil_right_kernel_coordinates` gives `y₁ = y₂ = y₃ = y₇ = 0`, so `y` lies in the scalar-pairing space. Take an output covector `z` killing every product `zorn (W xᵢ) y'`. Then `zorn_pencil_output_kernel_coordinates` gives `z₀ = z₁ = z₂ = z₆ = 0`, the vector space of output covectors. These are direct coordinate computations with the Zorn multiplication. `eq_zero_of_parallel_two` is the linear algebra behind them: a vector parallel to two minor-independent vectors is zero.

[Written proof](../../proofs/singular_six_circuit_supports.pdf)
