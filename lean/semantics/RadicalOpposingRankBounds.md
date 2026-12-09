# Opposing rank bounds on the constant Schur numerator

`zorn_radical_opposing_rank_bounds` takes a nonzero null input `x`. Its support fits within the local label set `L`. The completed matrix at `x` has the actual input and output factors in the prescribed blocks. The matrix whose rank is `ell` is the constant Schur numerator, namely the product of its lower-left block, conjugate left multiplication at `x`, and its upper-right block, with an overall minus sign.

The first bound uses the four-dimensional kernel of left multiplication at `x`. The image of conjugate left multiplication lies there. The lower-left block vanishes on the opposing input kernel of dimension `dB`, a subspace of that four-dimensional kernel. Thus at least `dB` dimensions are lost before taking the rank of the composite.

The second bound uses the span of active output factors, of dimension `8-dC`. The upper-right block has image there. The four-dimensional image of left multiplication at `x` is a subspace of that span killed by conjugate left multiplication. Thus at most `4-dC` dimensions reach the lower-left block. These bounds use the coordinate factorization and rank-nullity for restricted maps.

[Written proof](../../proofs/reducible_six_circuit.pdf)
