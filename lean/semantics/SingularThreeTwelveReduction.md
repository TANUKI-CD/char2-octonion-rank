# Reduction of the twelve-label bound to the wide case

[SingularThreeTwelveReduction.lean](../OctonionRank/LowerBound/SingularThreeTwelveReduction.lean).

`zorn_eleven_label_second_extras_rank`: for every length-eighteen decomposition `d` and every totally singular three-space `W` with exactly eleven active first-family labels, the second factors of the seven inactive labels `Finset.univ \ subspaceSupport d.a W` span at least six dimensions. The autotopy `g` from `zorn_singular_three_canonical_autotopy` moves `W` to the canonical space. `Decomposition.autotopyTransport` carries the support to the canonical support (`dot (d'.a i) (g x) = dot (d.a i) x`) and preserves all label span ranks.

`zorn_eleven_label_output_extras_rank`: the same holds for the output factors. The decomposition `swapSecondThird` exchanges second and output families. Its second coefficients are the polar duals of the old output vectors, an injective linear image, so ranks agree. Its first coefficients read conjugated inputs, so the conjugate of `W` has the same support.

`ZornNoElevenLabelWideExtras F` is the remaining proposition. It states that no such `(d,W)` has both inactive families of rank at least six. `zorn_singular_three_uses_twelve_of_no_wide_extras` derives `ZornSingularThreeUsesTwelve F` from it. Supports of three-spaces are at least eleven, and eleven gives one of the two narrow cases or the wide case.

On paper the wide case has both ranks exactly six (`stt_extras_b/c_rank_le_six`). It is now closed: `zorn_no_eleven_label_wide_extras` in SingularThreeTwelveBound, through the graded pole bound and the arrangement count of SingularThreeTwelveWide.

[Written proof](../../proofs/singular_three_space_gale_poles.pdf)
