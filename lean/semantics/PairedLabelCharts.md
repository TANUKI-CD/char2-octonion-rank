# Transport through the five-pair label chart

`root_pair_chart_fin_five` turns the partition of the ten labels into a bijection from `Fin 5 × Fin 2` to the label subtype. The root class of the first entry of a pair is exactly the two labels in that pair. `chart_pair_membership` says that a chart label belongs to the pair precisely when its first coordinate matches.

`normalized_frame_from_label_chart` transports the full, singleton-erasure, and pair-erasure ranks through the bijection. Subsets of at most four columns are independent by extension to a five-label independent set in the original 18 labels. The root hypotheses then provide the normalized pair frame and its nonzero scalings.

`every_single_erasure_preserves_rank_of_paired_chart` derives the singleton requirement from three disjoint rank-six pair deletions, full rank seven, and five-label independence. For any single label, two of the three pairs avoid it, giving the needed erasure estimate.

[Written proof](../../proofs/reducible_six_circuit.pdf)
