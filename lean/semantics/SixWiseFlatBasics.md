# Six-wise branch: hypotheses, mode cycle, null activity, and uniqueness

[SixWiseFlatBasics.lean](../OctonionRank/LowerBound/SixWiseFlatBasics.lean) sets up the six-wise branch: the activity of null and short inputs under six-wise independence and the ten-label bound. All declarations of the `SixWiseFlat*` modules live in the namespace `OctonionRank.SixWiseFlat`, except the final theorem. [Written proof](../../proofs/six_label_independence_and_maximal_flats.pdf)

## Hypotheses as predicates

`ZornSixWise d` says that for every set `I` of six label positions, the spans of `d.a`, `d.b`, and `d.c` on `I` all have dimension six. It is literally the hypothesis of `ZornSixWiseExcluded` and `ZornNoRegularTenFlat`. Labels are positions in `Fin 18`, so two equal or proportional coefficient vectors at different positions are counted twice and already violate the hypothesis.

`ZornNoTenFlat d` says that every ten positions span at least seven dimensions in each of the three families. Its negation, together with six-wise independence, gives ten positions of rank exactly six in some mode.

## Modes and the cyclic change

The Lean decomposition writes `zorn x y = ∑ t, (a_t·x)(b_t·y) c_t` with the coordinate pairing `dot`. A first input `x` is active at `t` when `dot (d.a t) x ≠ 0` (`activeLabels`), a second input `y` when `dot (d.b t) y ≠ 0`, and a third input `z` when `dot (d.c t) z ≠ 0` (`activeVectorLabels`). A third input `z` can also be read as the linear form `ζ = B_N(z', ·)` with `z' = polarDualCoordinates z`, since `B_N(c_t, polarDualCoordinates z) = dot (c_t) z`. This coordinate change is norm preserving, so "null" means the same thing in both readings.

`zornCycle d` is the cyclic mode change `d.toZornTrilinear.swapSecondThird.swapFirstSecond.toCoordinate`, already used in `SixCircuitComplete`. Lean proves the exact relations `dot ((zornCycle d).a i) (e x) = dot (d.c i) x`, `(zornCycle d).b i = d.a i`, `dot ((zornCycle d).c i) (e x) = dot (d.b i) x`, and `(zornCycle (zornCycle d)).a i = d.b i`, where `e = zornOutputCycleInputEquiv` (conjugation after the polar coordinate change, a norm-preserving coordinate permutation). The transport lemmas show that such a relation preserves label kernels (as images under `e`), ranks of label spans, active sets, supports of subspaces, and total singularity. `ZornSixWise.cycle` and `ZornNoTenFlat.cycle` transport the two hypotheses. A statement proved for the first mode of every decomposition therefore gives the second-mode statement (apply it to `zornCycle (zornCycle d)` with the same input) and the third-mode statement (apply it to `zornCycle d` with input `e z`).

## Ranks, Sylvester, and null activity

`finrank_labelSpan_eq_card` (at most six labels are independent), `six_le_finrank_labelSpan`, and `finrank_labelSpan_union_eq_six` (two rank-six sets sharing six labels have rank-six union) are the bookkeeping used throughout. `zorn_null_opposing_rank_sum` is Sylvester's inequality at a nonzero null first input: the two opposing ranks on the active labels sum to at most `4 + |active|`, because the slice has rank four (`firstSlice_zorn_rank_at_null`) and factors through the active labels. Its second and third mode versions are obtained by the cycle.

`zorn_sixWise_null_first_card` (and the second and third mode versions) is the rule "a null input with at most seven active labels is short": six-wise independence makes both opposing ranks equal to the activity up to six, and at least six at seven, so Sylvester leaves only activity four. The lower bound four for every nonzero input in each mode is also transported.

## Uniqueness of four-active inputs

`zorn_four_active_unique_of_family` (and its three mode instances) says that two inputs of one mode with four active labels are proportional when every ten labels of that family span at least seven dimensions. Otherwise they span a two-dimensional subspace killed by at least ten common inactive labels, whose span would then have dimension at most six.
