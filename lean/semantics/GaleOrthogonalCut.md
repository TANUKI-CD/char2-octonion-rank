# Weighted pairing on an exceptional label group

`gale_coordinate_image_of_opposing_orthogonality` uses `termEmbedding` to view the coordinates in a group as vectors supported on that group, and `termProjection` to restrict vectors to that group. Its first hypothesis says that the weighted image of an input vector supported on the group can be obtained from an output vector supported outside it. Subtracting these two term-space vectors gives an element of the kernel of the output map. The dimension identity makes the inclusion an equality after restricting to the group.

`gale_coordinate_weighted_pairing_zero_of_image` takes `g` in the annihilator of the input image and `f` in the kernel of the output map. Restricted to the group, `f` is a weighted input-image vector. Dividing by the nonzero group weights and extending by zero gives a vector killed by `g`. Expanding by coordinate columns gives the stated weighted sum.

`zorn_reducible_group_gale_residue_zero` applies this to a null tangent pencil and its erased group of the twelve labels. It uses the opposing kernel rank losses and the vanishing tangent compression to establish the two abstract hypotheses. The sum is over `i : A`, with each `i.1.1` denoting the original decomposition label, so the cancellation concerns exactly the prescribed exceptional group.

[Written proof](../../proofs/reducible_six_circuit.pdf)
