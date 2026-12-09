# The pairs associated to roots on the circuit labels

`rootPairClass` places each label of `A` and `B` in its own distinguished class and assigns each remaining label its root value. `rootPair` is the corresponding fibre in `D`. `root_pair_computation` says that the fibre of a label in `A` or `B` is that exceptional pair, while a label in `E` has its root fibre within `E`. Each fibre contains its label, and different classes have disjoint fibres.

`rank_six_pair_cut_matches_root_pair` assumes every designated pair leaves rank six when removed from the ten-label span, and every single deletion leaves rank seven. A competing two-label cut of rank six must belong to one class. If it crossed two different classes, applying the erasure rank inequality twice would leave six labels of rank at most four, contrary to independence of any five of them. Thus the competing cut is the full pair of either of its labels.

[Written proof](../../proofs/reducible_six_circuit.pdf)
