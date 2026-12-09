# The support contradiction with two short inputs and four bridge eigenlines

[Lean source](../OctonionRank/LowerBound/TwoShortConic.lean)

The two short first-mode inputs each use four original labels, their sets are disjoint, and the fixed six circuit labels are disjoint from both. The four supplied second-mode inputs are nonzero and null, with pairwise distinct projective lines. Each is supported on the six circuit labels and at most one specified label from each short support. These inputs and their supports are hypotheses of the theorem; they correspond to the four simple eigenlines of the bridge operator.

Each input consequently has activity at most eight. If the activity is eight, all six circuit labels and both specified labels survive. The first coefficient rank is at least seven because there are five independent circuit labels and evaluating at the two short first inputs separates the two extra labels. This contradicts the exact opposing rank six of any null eight-label slice. Activities five, six, and seven are excluded by the explicit prior hypothesis on the second mode. The four inputs must therefore each have activity four. The second-to-first coordinate symmetry transports these exact supports, and disjointness of distinct short supports then requires sixteen labels in a set of size at most fourteen.

[Written proof](../../proofs/smooth_six_circuit_two_short_roots.pdf)
