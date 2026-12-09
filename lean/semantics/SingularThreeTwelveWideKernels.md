# Extras of an eleven-label canonical restriction

[SingularThreeTwelveWideKernels.lean](../OctonionRank/LowerBound/SingularThreeTwelveWideKernels.lean).

Here `d` has length 18. `canonicalExtras d` is the complement of `canonicalLocal d`: the seven labels whose first coefficient is orthogonal to `W` (`canonicalExtras_card`).

- `stt_local_b_e6` and `stt_local_c7` are minimality lemmas. Every local label has second factor orthogonal to `e₆` and output factor with vanishing seventh coordinate. These come from `zorn_eleven_label_second_radical` / `_output_radical`. Hence the labels active at `e₆` (second mode) or at `e₇` (output mode) are extras (`stt_actB_e6_subset`, `stt_actC_e7_subset`).
- `mem_uOne_iff`: `U₁` is the right annihilator of `e₆`. `mem_uTwo_iff`: `U₂` is the set of `x` whose products all have vanishing seventh coordinate. Both spaces are totally singular, and they and the blocks `P`, `P'` have dimension four.
- `stt_singular_four_fourteen` uses the theorem `zorn_no_thirteen_label_singular_four`. It gives: every totally singular four-space has at least fourteen labels.
- `stt_sum_extras`: if `y` is orthogonal to all local second factors, `zorn x y` is the sum over extras only. `stt_seven_extras`: the seventh output coordinate is always a sum over extras.
- `stt_extras_b_rank_le_six` and `stt_extras_c_rank_le_six`: the seven extras have second and output ranks at most six. If the rank were seven, `U₂` (respectively `U₁`) would have support at most 13, against the fourteen-label bound. So in the wide case both ranks are exactly six.

[Written proof](../../proofs/singular_three_space_gale_poles.pdf) · [Written proof](../../proofs/totally_singular_four_space_exclusion.pdf)
