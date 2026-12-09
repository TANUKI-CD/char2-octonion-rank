# Hilbert-function balance of a Gale factorization

`homogeneousRowPairing n d row` maps an `η`-tuple of degree-`n` forms to the degree-`(n+d)` form `∑ row_k · v_k`. `homogeneousRowQuotientDimension` is the codimension of its range. `graded_gale_hilbert_dimension_balance` combines the residue injection (GradedGaleResidueInjection) with the kernel of the row pairing pushed forward by an injective Gale matrix `J`. It gives, in degree `n+1`: `rowQuot + |η|·C(n+3,2) ≤ C(n+d+3,2) + dim ker(slice map) + ∑_j dim ker G_J · (n+2)`. The statement is general in `ι, κ, τ, η`.

[Written proof](../../proofs/singular_three_space_gale_poles.pdf)
