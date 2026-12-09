# From weighted pairings to the inverse matrix corner

`gale_corner_weighted_sum_of_pairing` assumes that the left columns of the input frame are the actual input matrix `B` and the upper rows of the output frame are the actual output matrix `C`. For every coordinate of the lower-right corner, its inverse-input row defines a functional on the term space. Its inverse-output column is a vector in the term space.

The row annihilates the image of `B` because the corresponding off-diagonal block of `I' * I` vanishes. The column belongs to the kernel of `C` because the corresponding off-diagonal block of `O * O'` vanishes. The pairing hypothesis applies to precisely those two elements, for the same finite group and the same inverse slopes. Expanding each of them in coordinate basis vectors gives the zero matrix of weighted corner dyads claimed by the theorem.
