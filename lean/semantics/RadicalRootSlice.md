# Root slices of two opposing generators

`two_separated_labels_raise_rank_by_two` takes an original span whose labels vanish under two evaluations. Each of the two added labels has nonzero evaluation in exactly one of those coordinates, with the two coordinates opposite. The two evaluations show that both added labels are essential, so the rank rises by two.

`two_group_input_support_at_ratio` takes two inputs with supports `E₀ ∪ A` and `E ∪ B`, with `E₀ ⊆ E`, `E` disjoint from `A`, and `A` disjoint from `B`. At a nonzero scalar `t`, their difference `y - t • z` uses the union of the supports except the labels in `E₀` whose ratios equal `t`. On the common part, the denominator is nonzero. Outside the common part, one generator evaluation is zero and the other contributes.

`singleton_and_pair_generators_impossible` takes `E₀` of size three, `E` of size six, and pure groups of sizes one and two. A root of a label in `E₀` gives a nonzero vector in the common kernel with activity between six and eight. The exclusion of six and seven leaves a singleton root and activity eight. Its coefficient span in the original first mode contains the five surviving circuit labels together with one label from each pure group. The rank is at least seven, contrary to the rank at most six of the eight-label slice.

`two_pair_root_fibers` uses two generators with supports `E ∪ A` and `E ∪ B`, both groups having size two. The lower bound of eight active labels makes each root fibre have at most two labels. At a double fibre the opposing rank is at most six by the eight-label slice rule. A singleton has nine active labels and first coefficient rank at least seven by the two separated labels, so Sylvester's bound again limits the other opposing rank to six. Under the given full and smaller-span ranks, `two_label_fibers_of_rank_six_erasures` then forces rank seven and double fibres throughout.

`two_group_double_roots_no_essential_opposite_label` uses the two exceptional pairs and one circuit-root pair. Each can be erased by an eight-label slice. The three disjoint rank-six erasures force every individual deletion to preserve rank seven.

[Written proof](../../proofs/reducible_six_circuit.pdf)
