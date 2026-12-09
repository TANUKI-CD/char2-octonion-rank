# The output-side label count

[Lean source](../OctonionRank/LowerBound/FiveCircuitRadicalC.lean)

`zorn_radical_label_count_C` is the transposed form of `zorn_radical_label_count`: every inactive label has a zero coordinate on all relations among the local output columns (it is essential for the output span), is active somewhere on `W`, and the active second factors are jointly injective. The conclusion is again `28 ≤ 2|L| + #inactive`. The inactive labels vanish on `ker L_x` by the output residue argument; the leading numerator is bounded below through `schur_lead_rank_ge'` and `finrank_range_active_columns_ge` (the active columns span all but at most `#inactive` dimensions).

[Written proof](../../proofs/null_radical_schur_obstruction.pdf)
