# Support bounds and the annihilator of a four-label circuit

[FourCircuitGeometry.lean](../OctonionRank/LowerBound/FourCircuitGeometry.lean) collects the support bounds and the basic structure of the annihilator `W = labelKernel d.a S` of a four-label circuit `S`. Support of a subspace means `subspaceSupport d.a U`, the set of labels whose first form is nonzero somewhere on `U`. Its cardinality counts positions. [Written proof](../../proofs/twelve_singular_and_four_circuits.pdf)

General statements:

* `four_circuit_polar_zero_finrank_le_four`: a subspace on which the polar form vanishes has dimension at most four. The polar form is nondegenerate on `F^8`.
* `four_circuit_exists_null_pair` (algebraically closed field, characteristic two): a subspace containing two vectors with nonzero polar pairing contains null `u, v` with `zornPolar u v = 1`.
* `four_circuit_polar_zero_nonnull_support_lower`: a polar-zero subspace of dimension at least two containing a nonnull vector has support at least its dimension plus ten. This is the tangent-pencil bound, obtained from `zorn_polarZero_nonnul_injective_restriction_lower`.
* `four_circuit_three_space_support_lower` (premise `ZornSingularThreeUsesTwelve F`): every subspace of dimension at least three has support at least twelve. Nonnull subspaces use the bound `dim + 9`, totally singular three-spaces use the premise, and totally singular four-spaces use the intrinsic bound thirteen.
* `four_circuit_four_space_support_lower`: dimension at least four gives support at least thirteen.
* `four_circuit_singular_four_support_lower` (premise `ZornNoThirteenLabelSingularFour F`): a totally singular four-space has support at least fourteen.
* `four_circuit_five_space_support_lower`: dimension at least five gives support at least fourteen. Such a space is never totally singular.

Circuit statements, for `S.card = 4` with first coefficient rank three:

* `four_circuit_rank_eq_three`: rank at most three forces rank exactly three, because three labels are independent (`zorn_first_labels_through_three_independent`).
* `four_circuit_annihilator_support`: `W` has dimension five and support exactly `univ \ S`, the fourteen other labels. In particular no fifth label lies in the normal span.
* `four_circuit_extended_annihilator_finrank` (premise `ZornSingularThreeUsesTwelve F`): for `T` disjoint from `S` with `|T| ≤ 3`, `dim labelKernel d.a (S ∪ T) + |T| = 5`. In words, the first forms of up to three further labels are independent modulo the circuit.
* `four_circuit_extended_annihilator_support`: for `|T| = 1` or `2`, the support of that annihilator is exactly `univ \ (S ∪ T)`. That is thirteen or twelve labels.
* `four_circuit_radical`: the span `R` of the polar duals `polarDualCoordinates (d.a i)`, `i ∈ S`, has dimension three, lies in `W`, and is polar-orthogonal to all of `W`. `R` is the polar radical of `W` (dimension five, polar rank two). Lean records only the inclusion and the orthogonality, and that is all the later arguments use. Polar-zero-ness of `R` is `zorn_four_label_rank_three_normals_polar_zero`.
