# The pencils K and K'

[SingularThreeTwelveWidePencils.lean](../OctonionRank/LowerBound/SingularThreeTwelveWidePencils.lean).

Set `K = labelKernel d.b (canonicalExtras d)` and `K' = labelKernel d.c (canonicalExtras d)`. These are the second inputs and output covectors orthogonal to all extras.
- `stt_K_le_scalarBlock` and `stt_K'_le_vectorCoBlock`: `K ⊆ P` and `K' ⊆ P'`.
- `stt_finrank_K_ge` and `stt_finrank_K'_ge`: both have dimension at least two, because the extras' ranks are at most six.
- `stt_K_active_subset`: a nonzero element of `K` is active only on local labels.
- `stt_K_activity` and `stt_K'_activity`: a nonzero element of `K` or `K'` has at least six active labels. It is null (it lies in `P` or `P'`). Its activity is at least four and not five (NullSpans). Exactly four is excluded by `stt_kernel_intersection_obstruction`.
- `stt_pencils_six_obstruction` is the "pencil obstruction". There are no nonzero `y ∈ K` and `ζ ∈ K'` whose active labels both lie in one six-element set `S` of local labels. Both would have exactly six active labels. The spans of their active first factors have rank at most five, so their common kernel is at least three-dimensional and contradicts `stt_kernel_intersection_obstruction`.

This is the elementary replacement for parts of the written case analysis. The final module uses it to bound the Gale losses.

[Written proof](../../proofs/singular_three_space_gale_poles.pdf)
