# Full polynomial pencil and its inverse numerator

`polynomial_diagonal_numerator_product` states that the diagonal of affine weights and the diagonal of inverse numerators multiply to the common scalar `X*d` times the identity, in either order. The condition on labels outside `S` ensures that their weights are nonzero scalar multiples of `X`.

`completed_term_inverse_product` conjugates this relation by the fixed source and target frames. The completed pencil is `E*D*B`, while its inverse numerator is `B'*H*E'`. The four frame equations certify that the rectangular coordinate changes are inverse on both spaces. The resulting two products are scalar multiples of the identity in the completed coordinates.

`polynomial_corner_numerator_from_zero_exceptional_sum` takes the bottom rows of the inverse input frame and the right columns of the inverse output frame, supplied as `E` and `B`. Its hypothesis asserts that their dyads weighted by the inverse slopes cancel after summing all exceptional labels. The proof lifts that equality to the polynomial ring and multiplies by the common regular denominator. Only the regular-label numerator remains, with a factor of `X`. The conclusion gives the entire lower-right block entry by entry.
