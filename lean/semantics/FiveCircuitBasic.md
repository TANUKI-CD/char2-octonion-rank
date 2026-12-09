# The annihilator of a five-label dependence

[Lean source](../OctonionRank/LowerBound/FiveCircuitBasic.lean)

`five_circuit_annihilator_basic`: if `E` has five labels and `finrank (labelSpan d.a E) ≠ 5`, then the span has dimension four, `W = labelKernel d.a E` has dimension four, and `subspaceSupport d.a W` is exactly the complement of `E` (thirteen labels). A five-dimensional `W` would need fourteen labels; every four-space needs thirteen. The four-label independence hypothesis is not needed for this.

`five_circuit_polar_rank_two` (uses `ZornNoThirteenLabelSingularFour`): `W` contains null `u, v` with `B(u,v) = 1`, and `R = pairOrthogonal W u v` is two-dimensional and orthogonal to all of `W`. Polar rank zero is excluded by the polar-zero nonnull bound (fourteen) or the thirteen-label singular four exclusion; polar rank four by the regular four-space bound (fourteen). The proof that `R` is polar zero shows that otherwise `W` would be `ZornPolarRegular`. This is the first paragraph of the proof of `cor:five`.

[Written proof](../../proofs/twelve_singular_and_four_circuits.pdf)
