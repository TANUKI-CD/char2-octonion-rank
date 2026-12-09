# Dimension contributed by pair combinations

`finrank_of_submodule_and_quotient_image U W` is rank-nullity for the quotient map modulo `U` restricted to `W`. Its kernel corresponds to `W ⊓ U`, and its image is the image of `W` in that quotient.

`at_most_one_combination_outside_of_span_rank_le_three` takes five vectors `a i` and the exact set `J` of those outside `U`. The projected vectors indexed by `J` are linearly independent in the quotient, so they contribute at least `J.card` dimensions. Each other vector is nonzero, and every two distinct such vectors span two dimensions. Those inside `U` therefore contribute at least `min 2 (5 - J.card)` dimensions to the intersection. The upper bound of three on the full span gives `J.card ≤ 1`.

[Written proof](../../proofs/reducible_six_circuit.pdf)
