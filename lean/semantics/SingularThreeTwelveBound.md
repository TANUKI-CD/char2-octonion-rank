# Totally singular three-spaces use twelve labels

[SingularThreeTwelveBound.lean](../OctonionRank/LowerBound/SingularThreeTwelveBound.lean).

`zorn_singular_three_uses_twelve [CharP F 2] [IsAlgClosed F] : ZornSingularThreeUsesTwelve F`. Let `d` be any length-18 decomposition of the Zorn tensor and `W` any three-dimensional totally singular input subspace. Then at least twelve labels `i` have `d.a i` not orthogonal to `W` (`subspaceSupport d.a W`). These are the labels whose first factor does not vanish identically on `W`, counted with multiplicity: labels with proportional first factors are counted separately. [Written proof](../../proofs/singular_three_space_gale_poles.pdf)

The theorem has no premises. `ZornNoThirteenLabelSingularFour F` is the proved theorem `zorn_no_thirteen_label_singular_four`, used inside SingularThreeTwelveWideKernels, and the graded pole bound is proved, as `stt_zorn_graded_pole_bound` for `c = 7` together with SingularSixCircuit's `c = 8` case.

`zorn_no_eleven_label_wide_extras` is the wide case `ZornNoElevenLabelWideExtras F` stated on its own.

Proof structure:
- Supports of totally singular three-spaces have at least eleven labels (`zorn_singular_three_subspace_support_lower`).
- Eleven labels with narrow extras (rank at most 5 on either side) is excluded elementarily (Narrow, Reduction).
- The wide case is excluded by the pole-arrangement count (Wide, Arrangement, WideSums).
