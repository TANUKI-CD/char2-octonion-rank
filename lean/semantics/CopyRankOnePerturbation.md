# A square-zero rank-two operator cannot be lifted to a diagonal map

`square_zero_rank_two_no_rank_one_diagonal_lift` takes a square-zero operator of rank two on a four-dimensional space. The perturbation is the dyad associated to an arbitrary covector and vector. The intersection of the kernels of the covector and its composition with the square-zero operator has dimension at least two. On this intersection, the proposed diagonal lift has the same value as the square-zero operator and its square vanishes. A diagonal map has equal kernels for itself and its square, so the intersection must equal the two-dimensional kernel of the square-zero operator. This forces the covector to annihilate its image, making the intersection at least three-dimensional, a contradiction.

`primitive_spin_operator_scalar_of_rank_one_diagonal_lift` uses the scalar-square relation in trace-zero spin coordinates. Subtracting a scalar square root leaves a square-zero alternating operator. Nondegeneracy forces that operator to have rank two if it is nonzero. Applying the perturbation result then forces the original copy operator to be scalar.

[Written proof](../../proofs/smooth_six_circuit_two_short_roots.pdf)
