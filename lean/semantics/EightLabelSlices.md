# Opposing ranks for null slices on eight labels

[EightLabelSlices.lean](../OctonionRank/LowerBound/EightLabelSlices.lean) first proves that any first-mode subspace of dimension at least three needs at least eleven labels. Nonnull spaces use the nonnull lower bound. A totally singular subspace has dimension at most four and uses the corresponding intrinsic bound in dimension three or four.

If eight first factors of a length-eighteen decomposition had span rank at most five, their annihilator would have dimension at least three with at most ten available labels. This contradicts the preceding lower bound. The corresponding second- and third-factor statements are obtained by the checked Zorn trilinear mode changes. The changes apply an injective linear map to the selected factor vectors and preserve the dimension of their span. The third-mode factor coordinates in these statements are the original output vectors.

A nonzero null slice with eight active labels has matrix rank four. The two opposing ranks are bounded below by six using the eight-label result. The Sylvester bound on their sum is twelve, so both equal six. The second-mode version first uses trilinear symmetry to give a rank-sum bound for arbitrary activity and tracks the support at the conjugate of the new first input. The arguments use a length-eighteen decomposition and require characteristic two and algebraic closedness where the restriction bounds are invoked.

[Written proof](../../proofs/reducible_six_circuit.pdf) · [Written proof](../../proofs/singular_six_circuit_supports.pdf) · [Written proof](../../proofs/smooth_six_circuit_two_short_roots.pdf)
