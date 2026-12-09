# Activity five, six, and seven at a null slice

[Lean source](../OctonionRank/LowerBound/NullActivity.lean)

Activity here counts exactly those original labeled summands whose first forms do not vanish at the input. The input in each theorem is nonzero and null, so the slice rank is four.

At activity five, each opposing five-element family has rank five by hypothesis. Their sum is ten, exceeding four plus the activity. At activity six, the two opposing six-label sets are circuits with totally singular kernels under the five-wise hypothesis. The theorem excludes such a circuit using the stated previous exclusion on one opposing mode.

At activity seven, any five active labels give opposing rank at least five. If the full opposing rank were five, its common kernel would be three-dimensional and totally singular. It would use at most eleven of the original eighteen labels. The theorem's support hypothesis excludes this on both sides, making the opposing ranks at least six each. This violates the upper bound of eleven on their sum.

There is a second seven-label argument for the stage after singular six-circuits have been excluded. If the opposing rank on seven labels were five, any six of them form a circuit by five-wise independence and the two sets have the same kernel. The circuit kernel would be totally singular. This yields the later seven-label exclusion directly from the absence of singular six-circuits in both modes.

[Written proof](../../proofs/reducible_six_circuit.pdf) · [Written proof](../../proofs/smooth_six_circuit_two_short_roots.pdf)
