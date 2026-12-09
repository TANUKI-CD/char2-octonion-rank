# Term factorization of the actual polynomial slice

`zorn_left_polynomial_affine_matrix` says that the coordinate matrix of the polynomial left pencil is the sum of the base matrix and `X` times the direction matrix, both lifted from the base field. The equality follows from bilinearity of octonion multiplication.

`zorn_local_left_coordinate_matrix` uses the evaluated decomposition at a single first-mode vector. `L` is a finite set containing all its active labels. The matrix `O` has the surviving output factors as its columns. The matrix `I` has the surviving second-mode factors as its rows. Between them is the diagonal of the evaluated first-mode factor. Each side then has the same coordinate expression for every input basis vector.

`zorn_local_polynomial_factorization` uses the same coefficient matrices for two vectors, both vanishing on labels outside `L`. The polynomial diagonal has the base evaluations as its constant coefficients and the direction evaluations as its slopes. By the affine matrix identity, the product equals the full Zorn polynomial slice.
