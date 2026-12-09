# Unconditional five-wise independence

[Lean source](../OctonionRank/Results/FivePencilNoFiveCircuit.lean)

Over `[Field F] [CharP F 2] [IsAlgClosed F]`:

* `zorn_five_circuit_null_pencil_unconditional : ZornFiveCircuitNullPencil F`
* `zorn_no_five_circuit_unconditional : ZornNoFiveCircuit F`. Every five first coefficient vectors of every length-eighteen decomposition of the Zorn tensor are linearly independent (`finrank (labelSpan d.a S) = 5` for all five-label `S`). This is exactly the target proposition of Statements/ExclusionStatements.lean.

Both are `zorn_five_circuit_null_pencil` and `zorn_no_five_circuit_of_singular_bounds` (FivePencilExclusion.md), with the two hypotheses discharged by the proved theorems `zorn_no_thirteen_label_singular_four` (ThirteenSingularFourExclusion) and `zorn_singular_three_uses_twelve` (SingularThreeTwelveBound). Axioms: `propext`, `Classical.choice`, `Quot.sound`. Through mode symmetry (`zorn_circuit_conditions_all_modes`), this gives five-wise independence in all three modes for Results/ConditionalExactRank.lean.

[Written proof](../../proofs/five_circuit_compression.pdf)
