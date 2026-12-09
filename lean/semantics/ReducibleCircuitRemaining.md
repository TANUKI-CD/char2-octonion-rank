# Remaining distributions at a reducible radical

`zorn_reducible_six_circuit_radical_group_sizes` assumes a hypothetical length-eighteen decomposition, the six-label circuit, and its reducible frame. It also assumes five-wise independence and absence of totally singular six-circuits in each mode, as required for the support exclusions. The pure groups partition the labels that vanish at the radical, and each group has size at most three. Their combined size is at most four. The determinant and polarization threshold gives combined size at least three. Thus eight or nine labels are active at the radical.

At activity eight, exactly four surviving labels vanish. The singleton obstruction rules out a group of size one in either orientation. With each group of size at most three and total size four, they must both have size two.

At activity nine, there are three exceptional labels. An empty group would put the support of one of the two frame vectors inside the radical support. The one-group bound rules this out, so the group sizes are one and two, in either orientation. `zorn_reducible_six_circuit_remaining_two_pairs` applies the three-exception obstruction in both orientations. Its conclusion is the single remaining distribution, an eight-label radical with two pure pairs.

[Written proof](../../proofs/reducible_six_circuit.pdf)
