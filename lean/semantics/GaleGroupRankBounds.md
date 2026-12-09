# Dimensions of the Gale projections onto groups

`span_of_sliced_kernels_bounded_by_group_projection_ranks` assumes an injective evaluation map `B` and a factorization with one nonzero weight for each group of labels. For a kernel vector `y` in a slice, applying the weight diagonal to `B y` gives an element of `ker C`. Dividing by the weights expresses `B y` as a sum of projected relation vectors, one for each group. The sum of those projection dimensions bounds the dimension of the span of the original kernel vectors.

The dual factorization uses the coordinate-dual isomorphism on the label space. A diagonal weight map is self-adjoint under that identification, so the dual slices have the same group weights. Restricting the dual Gale rows to a group is equivalent to projecting the corresponding kernel in coordinates.

`grouped_gale_projection_equality_of_simple_root_at_each_group` applies the previously checked first-order identity to each group. The zero weight diagonal erases exactly that group, and the derivative diagonal is invertible there. The resulting equality between a scaled sparse input space and the projected relation space gives the sum-of-ranks identity. The coordinate-annihilator formula supplies the other projection dimension, so the two summed projection dimensions equal the total number of labels.

[Written proof](../../proofs/twelve_singular_and_four_circuits.pdf)
