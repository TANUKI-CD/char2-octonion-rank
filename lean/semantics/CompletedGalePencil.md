# Schur products and determinant orders of the completed pencil

`completed_gale_pencil_radical` takes four frame matrices with two-sided identities. Its full slice is `O * D * I`, using the diagonal of all affine weights. The full inverse numerator is `I' * J * O'`, using the diagonal of inverse numerators. Their products, in both orders, equal `X*d` times the identity. Here `d` is the product of weights with nonzero constant coefficient.

The hypothesis `hExceptional` is a single matrix equality about the inverse slopes on the complementary label set. The entries use the bottom rows of `I'` and right columns of `O'`. The inverse numerator's lower-right block is then `X • G`, where `G` is the regular comparison numerator. The hypothesis `hSlice` gives the two scalar inverse identities for the actual upper-left block and its conjugate `H`. The nonzero scalar `r` is the quadratic norm coefficient in the application. It also asserts the determinant of the upper-left block is nonzero and has order eight.

The equality of the two completed dimensions permits reindexing for determinant multiplication. The order of the full completed determinant is `k`, which counts labels outside `S`. The outputs give both cleared Schur products, the two determinant orders, and the equality of constant ranks `rank(G(0)) + 4 = rank(M(0)) + k`.

[Written proof](../../proofs/reducible_six_circuit.pdf)
