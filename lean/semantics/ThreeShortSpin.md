# Three pairwise nonorthogonal short inputs

`spin_four_terms_resolve_null_graph` resolves the four actual terms of the graph-shaped slice whose lower component sends `(u,v)` to `t • u + v`. The lower projection of the four output columns is surjective and hence a basis of the copy space. The term evaluations are the coordinates of `t • u + v` in that basis. Both components of each output are fixed by the graph condition. The actual unweighted dyad then has zero block sum and a diagonal lower-left block in this basis.

`zorn_three_short_frame_impossible` uses the two short inputs at the coordinate axes and the third at a nonzero finite parameter. Their active sets are disjoint and exhaust the twelve labels outside the erased six. The first two groups have zero lower-left block. Every lower-left block in the third group is diagonal in its graph basis. This gives one common diagonal algebra for the lower-left blocks of all twelve dyads.

`zorn_three_short_conic_frame_impossible` uses the support complement as the erased set. Its common kernel contains the three independent frame vectors, and the regular input `p+q` and twelve-label support bound force its dimension to be exactly three. Thus its six coefficient positions have rank five.

`zorn_three_pairwise_nonorthogonal_shorts_impossible` starts with any three nonzero-null directions of pairwise nonzero polar pairing, each with four active labels. It scales the middle direction to pair to one with the first and subtracts the hyperbolic components from the third. The residual norm is the product of the two nonzero components. A nonzero square root normalizes the residual. In this frame the third direction is a nonzero scalar multiple of the specified finite conic representative. Scaling preserves the active labels.

[Written proof](../../proofs/smooth_six_circuit_two_short_roots.pdf)
