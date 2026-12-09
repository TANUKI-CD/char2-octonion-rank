# Total Gale losses are at most one on each side

[SingularThreeTwelveWideSums.lean](../OctonionRank/LowerBound/SingularThreeTwelveWideSums.lean).

These results hold for every decomposition with eleven local labels, in char 2 over an algebraically closed field. They do not use the wide hypothesis.
- `stt_two_lossB_element`: take two independent loss vectors supported on groups `J₁` and `J₂`. A combination with `e₆` gives a nonzero `y ∈ K` whose active labels lie in `J₁ ∪ J₂`. Here `K` is the common kernel of the extras' second factors. `stt_two_lossC_element` is the output-side analogue with `e₇` and `K'`.
- `stt_lossB_le_one` and `stt_lossC_le_one`: one group has loss at most one on each side. Two independent loss vectors would give an element of `K` with at most three active labels, while `stt_K_activity` requires at least six.
- `stt_two_groups_both_losses`: two distinct groups cannot both have losses on both sides. The resulting `y ∈ K` and `ζ ∈ K'` would be supported on the same six labels, which the pencil obstruction forbids.
- `stt_sum_lossB_le_one` and `stt_sum_lossC_le_one`: `Σ_J galeLossB J ≤ 1` and `Σ_J galeLossC J ≤ 1`. If two groups `J`, `K` have second losses, `stt_K_activity` forces both to be triples. Sylvester (`|J| ≤ lossB + lossC + 1`, each loss ≤ 1) then forces output losses on both, which contradicts the previous item.

With these bounds, `d_B = 5 - Σ lossB` and `d_C = 5 - Σ lossC` lie in `{4, 5}`.

[Written proof](../../proofs/singular_three_space_gale_poles.pdf)
