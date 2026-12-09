# Two short roots and their bridge factors

[Lean source](../OctonionRank/LowerBound/ActualSpinBridge.lean)

The two null first inputs have mutual polar pairing one and each has exactly four active labels. Their disjoint active sets and the complement of the six common erasures determine the four bridge labels. The spin maps use that actual ordered choice of frame. The equivalences indexing the short groups enumerate their four original labels.

In the top group the weight of the slice at the first short point is absorbed into its second factor. In the bottom group the weight at the second short point is absorbed in the same way. Their values at the radical relative to those weights are the ratios $\alpha$ and $\beta$. The resulting bridge operator $D$ is diagonal on the top copy basis with values $\alpha$. Its inverse is diagonal on the bottom copy basis with values $\beta$. The kernel equation tests the four original bridge terms using their actual weights at the radical. Every local label has a nonzero radical weight, so the bridge condition also gives vanishing of the unweighted second-form evaluations.

At any finite nonzero parameter the bridge labels do not vanish because their first forms vanish at both short inputs and are nonzero at the radical. The remaining zero labels in the two short groups correspond to the eigenvalues $\tau$ of $D$ and $1/\tau$ of $D^{-1}$. Their equal multiplicities give degree twice the first multiplicity. With exactly two short points and no degree-four point, the allowed degrees force the four $\alpha$ values to be distinct. The four resulting input eigenlines are nonzero, pairwise projectively distinct, and null. Their supports have at most one label of each short group along with the six erased labels. The argument in `TwoShortConic` forces four disjoint four-label supports in a set of at most fourteen.

[Written proof](../../proofs/smooth_six_circuit_two_short_roots.pdf)
