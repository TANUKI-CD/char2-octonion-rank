# Statements of the exclusions

[ExclusionStatements.lean](../OctonionRank/Statements/ExclusionStatements.lean) fixes the propositions used to assemble the rank-eighteen contradiction.

## Common conventions

Each proposition quantifies over every decomposition `d` of length eighteen of the Zorn tensor over the field `F`, and speaks about its first coefficient family `d.a`. The first coefficient of a label is a covector, paired with first inputs by the coordinate dot product.

Mode symmetry carries each statement to the other two families. The verified output cycle of the modes, `toZornTrilinear.swapSecondThird.swapFirstSecond.toCoordinate`, sends any decomposition to another decomposition of the same length. Its first family is the third family of the original, transported by a fixed norm-preserving linear equivalence. Applying the cycle twice gives a decomposition whose first family is literally the second family of the original. A statement about first families of all decompositions is therefore a statement about every mode. See [ModeSymmetry.md](ModeSymmetry.md) and [ConditionalExactRank.md](ConditionalExactRank.md).

Counting conventions:
- `subspaceSupport d.a W` is the set of label positions active somewhere on `W`. Positions are counted separately even when their coefficient vectors are proportional. "A subspace uses k labels" means that this set has `k` elements.
- `labelSpan d.a S` is the span of the coefficient vectors at the positions in `S`. Its dimension falls below `S.card` exactly when those positions are dependent, including when two positions carry proportional vectors.

## The statements

- `ZornNoThirteenLabelSingularFour`: no totally singular four-dimensional input subspace has exactly thirteen active labels. [Written proof](../../proofs/totally_singular_four_space_exclusion.pdf)
- `ZornSingularThreeUsesTwelve`: every totally singular three-dimensional input subspace has at least twelve active labels. [Written proof](../../proofs/singular_three_space_gale_poles.pdf)
- `ZornNoFourCircuit` and `ZornNoFiveCircuit`: every four, respectively five, first coefficient vectors are independent. Together with the verified independence of every three, this is the absence of circuits of length at most five. [Four labels](../../proofs/twelve_singular_and_four_circuits.pdf), [five labels](../../proofs/five_circuit_compression.pdf)
- `ZornNoSingularSixCircuit`: no six-label circuit has a totally singular annihilator. A circuit (`ZornSixLabelCircuit`) has span of dimension five with every five-element subset independent, so its annihilator is three-dimensional. [Written proof](../../proofs/singular_six_circuit_supports.pdf)
- `ZornSixWiseExcluded`: no decomposition has every six coefficient vectors independent in all three modes simultaneously. The second and third families `d.b` and `d.c` appear literally. [Written proof](../../proofs/six_label_dependence.pdf)
- `ZornNoRegularTenFlat`: with six-wise independence in all three modes, no ten first coefficient vectors span exactly six dimensions with a polar-regular two-dimensional common annihilator. By Theorem `flat` of the maximal-flat note, whose totally singular case is `thm:singular` of the polar obstructions note, every ten first coefficients of rank six under six-wise independence have such an annihilator. The paired-geometry notes exclude it. [Maximal flat](../../proofs/six_label_independence_and_maximal_flats.pdf), [regular annihilator](../../proofs/maximal_flat_polar_obstructions.pdf)
