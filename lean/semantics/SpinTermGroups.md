# Labeled sums in a spin frame

[Lean source](../OctonionRank/LowerBound/SpinTermGroups.lean)

The linear equivalences on the spin pairs express the original input and output spaces in block coordinates. For any label set containing the active labels, `spin_term_sum_on_active` gives the precise original restriction after applying these coordinate changes. All extra summands in that set have zero weights. Labels outside the set make zero contribution.

A sum of four terms equal to either block projection uses the four individual basis columns and their dual evaluations in the projected block. The bottom case swaps the two coordinates of the top case. In either block the contribution with different first weights is the resulting diagonal operator in that copy basis.

The abstract bridge sum takes exactly four remaining terms. Its coordinate maps send the evaluations of those terms to the output via the two block column maps. The resulting common kernel consists of pairs $(u,Du)$, with $D$ diagonal in the first short basis and $D^{-1}$ diagonal in the second. If the eigenvalues in the first basis are distinct, the reciprocal multiplicity formula singles out one second-basis coordinate for each eigenline. The theorem states precisely that all other coordinate evaluations vanish at the given pair.

[Written proof](../../proofs/smooth_six_circuit_two_short_roots.pdf)
