# Opposing kernels of a pure group

`zorn_reducible_group_opposing_kernels` starts with six omitted labels `E` and three vectors `p,q,z` in their first-mode annihilator. The assumptions give a null pencil spanned by `p,z` and a regular slice at `p+q`. The twelve surviving labels are `L`. The group `A` consists of the survivors vanishing at `p` and `z`, and `K` is its complement in `L`. The second- and output-mode kernels `Y,Z` annihilate all labels in `K`.

The dimension sum equals the size of the erased group by the opposing rank-loss calculation. Both kernels are totally singular because they vanish on the entire active support of the nonzero null slice at `p`. Their supports can only use labels outside `K`, namely `E ∪ A`.

`zorn_second_null_pencil_support_ge_nine` transports the nine-label support bound through cyclic symmetry. It applies to a two-dimensional totally singular subspace in the second mode under the circuit hypotheses in all modes. `zorn_two_term_group_opposing_dimensions` uses this bound and the corresponding output bound. When `A` has two labels, either dimension being two would place a totally singular pencil on at most eight labels. Both dimensions must therefore be one.

[Written proof](../../proofs/reducible_six_circuit.pdf)
