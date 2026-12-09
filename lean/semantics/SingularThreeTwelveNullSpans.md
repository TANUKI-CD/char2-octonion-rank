# Spans of factors at null points with four or six active labels

[SingularThreeTwelveNullSpans.lean](../OctonionRank/LowerBound/SingularThreeTwelveNullSpans.lean).

Here a null point is a nonzero `x` with `zornNorm x = 0`. `activeLabels d x` is the set of labels `t` with `dot (d.a t) x ≠ 0`. `activeVectorLabels d.b y` and `activeVectorLabels d.c ζ` are the analogous sets in the second and output modes.

- First mode, `x` null:
  - `stt_labelKernel_le_ker`: the common kernel of the active second factors is contained in `ker (zornLeft x)`.
  - `stt_null_four_active_labelKernel`: with exactly four active labels the two spaces coincide. Both have dimension four: left multiplication by a null vector has rank four, and four labels cut at most four dimensions.
  - `stt_null_six_active_second_rank_ge` / `_output_rank_ge`: with exactly six active labels, `r = 18`, and char 2, both active families span at least five dimensions.
  - `stt_null_six_active_spans`: with exactly six active labels, both active families span at most five dimensions.
- Second mode (`stt_second_*`): the same statements, transported by the mode swap `swapFirstSecond` and the conjugation of `stt_swap_b_dot`.
- Output mode (`stt_output_*`): the same statements, transported by the cyclic mode change of `stt_cycle_b_dot` / `stt_cycle_active`. The output covector `ζ` becomes the input `zornConjugate (polarDualCoordinates ζ)`, which is null and nonzero when `ζ` is (`stt_output_null`, `stt_output_ne_zero`).
- `stt_second_null_activity` and `stt_output_null_activity` (`r = 18`, char 2, algebraically closed): a nonzero null vector in the second or output mode has at least four active labels, and not exactly five. Fewer than four is excluded by the four-label kernel identification. Five is excluded by the proved thirteen-label exclusion for totally singular four-spaces.

These are the null-vector activity facts used in the wide case of the twelve-label bound. Every mode is proved separately. [Written proof](../../proofs/singular_three_space_gale_poles.pdf)
