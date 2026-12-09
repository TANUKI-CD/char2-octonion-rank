# Orders and ranks for the cleared Schur block

`cleared_radical_schur_orders` assumes a left slice `L` with determinant order eight and conjugate `H` satisfying both inverse identities at scale `X ^ 2 * C a`. The full completed block matrix has nonzero determinant. The two displayed full products with the inverse numerator give `X*d` times the identity. The lower-right block of that numerator is `X • G` after residue cancellation.

If `k` is the order of the completed determinant, the triangular determinant identity and the order eight of `L` give order `k` for the Schur numerator `M`. Its two products with `G` have scalar `X ^ 2 * C a * d`. The combined determinant order is eight because the size is four and the constant coefficient of `d` is nonzero. This yields order `8-k` for `G`.

The ranks named `ell` and `u` are those of `M` and `G` evaluated at zero. The complementary column calculation gives the order of `M` as the nullity of its evaluation plus `u`. After rank and nullity for the size-four matrix, that equality gives `u + 4 = ell + k`.

[Written proof](../../proofs/reducible_six_circuit.pdf)
