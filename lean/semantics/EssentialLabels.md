# Rank lost at singleton roots

`labelSpan v S` forms the span of the vectors with labels in `S`. Different labels may carry the same vector. Erasing a label erases only that position, so the span can remain unchanged. A label is essential precisely when its vector is outside the span after the erasure.

`finrank_labelSpan_add_essential` says that if every label in a set (P) disjoint from (A) is essential in the full union, the union's span has dimension (dim\langle A\rangle+|P|). The proof inserts the essential labels one by one. Essentiality persists after removing other labels because the remaining span gets smaller.

In `finrank_labelSpan_le_of_erasures`, every marked erasure leaves rank at most (b). If the full rank exceeds (b), every marked label is essential, and restoring one label also shows that the full rank is at most (b+1). When (dim\langle A\rangle+|P|>b+1), these conclusions contradict each other. The smooth-case proof uses this once with nine marked labels and (b=6), and once with four marked labels, a base span of rank at least five, and (b=6). [Lean erasure lemmas](../OctonionRank/LowerBound/EssentialLabels.lean), [written terminal argument](../../proofs/smooth_six_circuit_two_short_roots.pdf)
