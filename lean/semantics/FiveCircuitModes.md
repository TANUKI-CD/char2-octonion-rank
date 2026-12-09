# Opposing-mode support bounds

[Lean source](../OctonionRank/LowerBound/FiveCircuitModes.lean)

`zorn_second_mode_as_first` and `zorn_third_mode_as_first` cycle the trilinear decomposition (`ModeSymmetry`) so that subspace supports of the second coefficients, respectively of the output coefficients after an injective coordinate change, become first-mode supports. Consequences: two-dimensional subspaces of second inputs or output covectors need eight labels; three-dimensional ones need twelve, given `ZornSingularThreeUsesTwelve`.

`zorn_null_not_seven_active`: a nonzero null first input never has exactly seven active labels (seven labels span at least six dimensions in modes two and three; Sylvester for the rank-four slice).

[Written proof](../../proofs/five_circuit_compression.pdf) · [Written proof](../../proofs/twelve_singular_and_four_circuits.pdf)
