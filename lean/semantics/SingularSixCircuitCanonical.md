# Coordinate facts for W = ⟨e₀,e₁,e₂⟩

`zorn_dot_decomposition` expands `dot (zorn x y) z` over the decomposition. `zorn_eq_zero_of_complementary_kernels` and `zorn_dot_eq_zero_of_covering_kernels` state the following. If every label is killed by at least one of the inputs, through its own coefficient family, then the product or the full contraction vanishes.

In canonical coordinates:
- `zorn_canonical_right_annihilator`: `zorn w y = 0` for all `w ∈ ⟨e₀,e₁,e₂⟩` forces `y` onto the coordinate line `e₆`. This is the missing second input `y₀`.
- `zorn_canonical_output_annihilator`: An output covector annihilating all products with `W` is a multiple of the last coordinate. This is `z₀`.
- `zorn_missing_lines_contraction`: These two missing lines have zero full contraction for every first input.
- `zorn_second_kernel_against_last_coordinate`: A second input `p` whose products are all annihilated by `z₀` has `p₁=p₂=p₃=p₇=0`. So it lies in the scalar-pairing four-space `(c,0,Y,0)`.
- `zorn_output_kernel_against_sixth_coordinate`: An output covector annihilating all products with `y₀` has `ζ₀=ζ₁=ζ₂=ζ₆=0`. So it lies in the four-space of the upper-three, lower-one, lower-two, and last coordinates.

[Written proof](../../proofs/singular_six_circuit_supports.pdf)
