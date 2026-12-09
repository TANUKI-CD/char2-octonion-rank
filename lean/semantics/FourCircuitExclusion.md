# No four-label circuit of first coefficients

[FourCircuitExclusion.lean](../OctonionRank/LowerBound/FourCircuitExclusion.lean) proves

```
theorem zorn_no_four_circuit [Field F] [CharP F 2] [IsAlgClosed F]
    (h13 : ZornNoThirteenLabelSingularFour F) (h12 : ZornSingularThreeUsesTwelve F) :
    ZornNoFourCircuit F
```

`ZornNoFourCircuit F` (in `Statements/ExclusionStatements.lean`) says the following. For every length-eighteen decomposition `d` of the Zorn tensor over `F` and every set `S` of four labels, the span of the first coefficient vectors `d.a i`, `i ∈ S`, has dimension four. The labels are positions, so two equal or proportional vectors at different labels already give a dependency. Because the two premises are statements about the first mode of every decomposition, the theorem holds for every decomposition. The other modes follow from mode symmetry, which is not part of this statement.

The premises are two support statements. `ZornNoThirteenLabelSingularFour F`: no totally singular four-space has support exactly thirteen. `ZornSingularThreeUsesTwelve F`: every totally singular three-space has support at least twelve. Both are used: the first in `four_circuit_label_nonzero_on_radical` and in the singular-radical case, the second throughout.

The proof: the span has dimension at most four. If it were at most three, it would be exactly three (`four_circuit_rank_eq_three`). Then either the radical `fourCircuitRadical d S` is totally singular, excluded by `four_circuit_singular_radical_impossible`, or its null vectors form a plane `R₀`. In the latter case the central labels (those vanishing on `R₀`) number zero, one, two, or at least three. These are excluded by `four_circuit_no_central_impossible`, `four_circuit_one_central_impossible`, `four_circuit_two_central_impossible`, and `four_circuit_three_central_impossible`.

The zero-central case and the singular-radical case are proved by the thirteen-label obstructions, the twelve-label threshold, and support counting.

[Written proof](../../proofs/twelve_singular_and_four_circuits.pdf)
