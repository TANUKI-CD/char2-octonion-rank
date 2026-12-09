# Root fibres and opposing rank drops

`singleton_root_fibers_number_even` treats a function assigning a root to each of six labels. On the image of the function every fibre is nonempty. If each fibre has size at most two, separating the singleton and double fibres expresses six as the number of singleton fibres plus twice the number of double fibres. The number of singleton fibres is therefore either zero or at least two.

`two_label_fibers_of_rank_six_erasures` considers ten labels `D` containing these six `E`, and a coefficient family on the ten labels. At every root, deleting its fibre leaves coefficient rank at most six. Deleting just one label in a fibre can restore at most one of the deleted columns, so each individual deletion leaves rank at most seven. If the full rank exceeded seven, all six labels would have to be essential. The four labels outside `E` have rank at least three, which contradicts this pattern through the essential-label bound. The given lower bound of seven makes the full rank seven.

At full rank seven, any singleton fibre is an essential label. Two singleton fibres would leave eight labels of rank five after their deletion, contrary to the eight-label capacity premise. The parity result thus forces every fibre to have two labels. In the circuit application the function is the ratio of the two generator evaluations on a circuit label, and the rank is on an opposing span.

[Written proof](../../proofs/reducible_six_circuit.pdf)
