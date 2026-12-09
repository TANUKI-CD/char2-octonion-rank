# Both opposing inputs use the full support of a pure pair

`label_independent_of_five_wise` extends a label set of at most five elements to five labels. Rank five on that larger set gives independence on the original labels by restriction.

`zorn_two_label_group_opposing_full_supports` assumes two nonzero null inputs in opposite modes with supports contained in the six circuit labels and the two pure labels. Each uses at least one pure label, and their two local evaluation vectors satisfy weighted orthogonality with nonzero weights. The two coordinate vectors are either nonzero in both entries or supported on complementary single coordinates.

The complementary coordinate case would give two inputs with at most seven active labels, hence two shorts under the null support exclusions. Zero full contraction and independent first coefficients make their supports disjoint, contrary to short support intersection. In the remaining case both inputs use both local labels. Neither one can be short because that same contraction argument would require disjoint support. The upper support bound of eight and the excluded activities force both supports to be the full eight-label set.

`zorn_reducible_pair_supplies_full_opposing_supports` provides the two inputs for an actual pure group of size two. Each opposing subspace has dimension one. The regular slice at `p+q` makes the whole twelve-label input map injective and output map surjective, so the two chosen nonzero vectors each use at least one of the two pure labels. The full contraction is zero by the singular pencil identity. Evaluation at `q` gives the two-coordinate weighted pairing, because `q` vanishes on the circuit labels and sees the two pure weights. The vectors lie in the opposing kernels of the radical slice as well.

[Written proof](../../proofs/reducible_six_circuit.pdf)
