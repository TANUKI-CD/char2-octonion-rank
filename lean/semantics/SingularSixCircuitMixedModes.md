# Reading second inputs and output covectors as first inputs

For a decomposition `d` and a nonzero null output covector `z`, `zorn_output_as_first` gives a decomposition `D` (the output cycle) and a nonzero null first input `x` with `activeLabels D x = activeVectorLabels d.c z`. `zorn_second_as_first` does the same for second inputs (swap of the first two modes). `zorn_output_second_pair` and `zorn_second_first_pair` transport a pair (output covector, second input), respectively (second input, first input), to a (first input, second input) pair of one decomposition with the same active label sets. This lets the disjoint-support lemmas, stated for first and second inputs, be applied in the other modes.

`zorn_null_activity_bounds [IsAlgClosed F] h12 h5` says that a nonzero null first input of any length-18 decomposition has at least four active labels, and neither five nor seven.

[Written proof](../../proofs/singular_six_circuit_supports.pdf)
