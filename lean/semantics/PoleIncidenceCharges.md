# Counting charges at intersections of pole lines

For a point on `m` pole lines, two orders whose sum is at least `m - 1` contribute at least `poleBaseLengthCharge m` to the combined jet dimension. For multiplicities two through six the charges are one, two, four, six, and nine. The Lean theorem bounds the combined dimensions using the two binomial coefficients separately.

`pole_line_pairs_counted_at_their_intersection` assumes that every pair of pole lines occurs together at an indexed intersection point and cannot occur together at two distinct points. It counts these pairs as the disjoint union of the two-element subsets of the incident-line sets. The two-thirds estimate loses at most two units of three times the length at each five-fold point. With at most eleven lines there are at most two such points because three incident sets of size five with pairwise intersections of size at most one would require at least twelve lines.

`pole_base_length_lower_with_sixfold` separates the nine-unit charge at a six-fold center and uses the pair count across that center. The numerical comparison for ten through twelve poles is stated separately from the algebra giving the corresponding upper bounds.

[Written proof](../../proofs/singular_three_space_gale_poles.pdf)
