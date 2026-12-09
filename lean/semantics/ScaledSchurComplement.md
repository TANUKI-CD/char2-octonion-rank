# Scaled Schur complement

The four blocks `L,P,Q,J` describe one linear map in fixed decomposed source and target coordinates. The square block `H` is a scaled inverse of `L`, with scale `r`. The Schur numerator in all three statements is `r • J - Q*H*P`. Its left and right factors refer to the original block order.

`scaled_schur_determinant` right multiplies by a triangular change matrix whose diagonal blocks are the identity and `r` times the identity. The resulting upper-right block vanishes. The claimed determinant identity includes the factor `r ^ Fintype.card n` from that change matrix.

`scaled_schur_mul_inverse_corner` assumes a second block matrix has lower-right block `a • G`, and that its product on the right of the original matrix is `a*d` times the identity. The upper-right and lower-right block equations eliminate the other corner. Cancellation by the nonzero scalar `a` over a domain gives the claimed product with `G`. `inverse_corner_mul_scaled_schur` assumes the opposite full product and obtains the opposite Schur product by transposition.

[Written proof](../../proofs/reducible_six_circuit.pdf)
