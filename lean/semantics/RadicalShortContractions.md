# Disjoint support from the null-slice pairing

The two active-kernel lemmas identify the implications of annihilating all opposing labels active at a slice. The input annihilator lies in the slice kernel. An output vector in the other annihilator evaluates to zero on every output of that slice. Both conclusions follow term by term.

`zorn_opposing_supports_disjoint_of_zero_contraction` assumes the first coefficient vectors on the active support of the second input are independent. If its full contraction with an output vector vanishes, the coefficient of every such first vector is zero. It is the product of the second evaluation, which is nonzero by activity, and the output evaluation. Thus the second and output supports are disjoint.

`zorn_opposing_null_kernel_input_disjoint_of_dimension_ge_two` fixes a second input in the kernel of a nonzero null slice and a preimage under conjugate left multiplication. Evaluation on that preimage is one functional on the opposing output kernel. The dimension assumption gives a nonzero output vector killed by this functional. The contraction factorization and the independent first coefficients give disjointness from the second support. Membership in the output annihilator also gives disjointness from the active first support. The output vector is null by the null-slice kernel property.

[Written proof](../../proofs/reducible_six_circuit.pdf)
