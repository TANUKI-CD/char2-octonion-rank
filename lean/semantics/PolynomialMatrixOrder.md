# Determinant orders from columns

`polynomial_det_order_ge_column_orders` measures order at the origin using `natTrailingDegree`. The determinant is assumed nonzero, since Lean assigns trailing degree zero to the zero polynomial. The hypothesis for entry `i,j` is divisibility by `X ^ a j`. The common factor from column `j` is therefore counted once in the sum of orders.

`polynomial_det_order_ge_after_column_change` applies the preceding bound after right multiplication by a matrix invertible at the origin. The determinant of the change matrix has nonzero constant coefficient, so its trailing degree is zero. The bound transfers to the original matrix.

`polynomial_det_order_lower_from_product_zero` constructs the changed columns from a basis adapted to two nested spaces. The constant product identity puts the range of the second matrix at zero inside the kernel of the first. Each basis vector in that range can be lifted by applying the full second polynomial matrix to a constant preimage. Applying the first matrix to such a lift gives a column divisible by `X ^ 2`. The remaining basis vectors in the kernel give columns divisible by `X`. Their total yields the claimed lower bound.

`polynomial_det_orders_of_complementary_product` applies the bound in both orders of multiplication. The common product is diagonal with scalar entry `X ^ 2 * d`, where `d.coeff 0 ≠ 0`. Its determinant has order twice the size. The two column bounds sum to that order, so each is exact. The rank and nullity in the claimed order are for the two matrices evaluated at zero.

[Written proof](../../proofs/null_radical_schur_obstruction.pdf) · [Written proof](../../proofs/reducible_six_circuit.pdf)
