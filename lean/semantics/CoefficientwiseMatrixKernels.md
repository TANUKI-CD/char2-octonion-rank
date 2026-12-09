# Scalar matrices acting coefficientwise

`coefficientwiseMatrixMap A` applies a scalar matrix `A : Matrix I J F` to vectors with entries in any `F`-module `M`. In this development `M` is a space of homogeneous forms. `finrank_coefficientwise_matrix_kernel` gives `dim ker = dim ker A · dim M`. `coefficientwise_matrix_range_eq_kernel` transfers exactness `range B = ker G` to the coefficientwise maps. These lemmas let the graded Gale estimates treat scalar matrices and form-valued vectors uniformly.
