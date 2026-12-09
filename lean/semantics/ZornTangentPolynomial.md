# Polynomial Zorn multiplication on a tangent line

`zornLeftCoordinateMatrix` has as its `j`th column the product of the chosen left operand with the `j`th coordinate vector. `zorn_left_coordinate_matrix_mulVecLin` identifies the linear map of this matrix with left multiplication itself. The map lemma transports every entry through a ring homomorphism.

`zornPolynomialPencil x w` is the vector of polynomials with entries `C (x i) + X * C (w i)`. Evaluation at zero gives `x`, and conjugation is entrywise compatible with this affine expression. The norm identity has constant term `N(x)`, linear term given by the polar pairing, and quadratic term `N(w)`.

`zorn_null_radical_polynomial_inverse` sets the first two norm coefficients to zero and proves both product identities with the conjugate polynomial pencil. Their right-hand side is `X ^ 2 * C (zornNorm w)` times the identity. `zorn_null_radical_polynomial_determinant_order` assumes the base vector is nonzero and the direction regular. Both constant multiplication maps have rank four. The complementary polynomial order lemma then gives determinant order eight and proves nonvanishing.

[Written proof](../../proofs/reducible_six_circuit.pdf)
