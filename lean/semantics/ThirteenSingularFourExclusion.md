# No thirteen-label totally singular four-space, and corollaries

[ThirteenSingularFourExclusion.lean](../OctonionRank/LowerBound/ThirteenSingularFourExclusion.lean) proves the main proposition and the first-mode five-label corollary of [totally_singular_four_space_exclusion.tex](../../proofs/totally_singular_four_space_exclusion.pdf).

## Main theorem

`zorn_no_thirteen_label_singular_four : ZornNoThirteenLabelSingularFour F` holds for `[Field F] [CharP F 2] [IsAlgClosed F]`. Unfolded, it says the following. For every decomposition `d` of the Zorn tensor with exactly eighteen summands and every subspace `W` of first inputs with `finrank F W = 4` and `zornNorm x = 0` on `W`, the number of label positions `t` with `dot (d.a t) x ≠ 0` for some `x ∈ W` is not thirteen. Labels are positions, so proportional coefficient vectors are counted separately. No other proposition of `ExclusionStatements` is assumed. In particular `ZornSingularThreeUsesTwelve` is not used, only the intrinsic bounds thirteen and eleven. The axioms are `propext`, `Classical.choice`, and `Quot.sound`.

After transport (`exists_decomposition_standard_singular_four`) the space is standard. `restricted_outputs_mem` is the minimality principle: if the restriction rank is at least the number of active labels, their output factors lie in any subspace containing all restricted outputs. With the intrinsic rank thirteen it puts the thirteen local output factors in the hyperplane `v₇ = 0`. [`exists_small_scalar_space`](ThirteenSingularFourSupport.md) gives a totally singular three-space `Y` of scalar second inputs, all of whose products have last coordinate zero, active on at most six local labels. By `zorn_singular_three_second_support_lower` at least eleven labels are active on `Y` in the second mode. Hence all five nonlocal labels are active and the second-mode restriction to `Y` uses exactly eleven labels. The swapped decomposition makes it a first-mode restriction of rank at least eleven. Minimality puts the five remaining output factors in the same hyperplane. Then the coefficient of `e₇` in `zorn e₇ e₇` would vanish, a contradiction.

## Other modes

`zorn_no_thirteen_label_singular_four_second` is the same exclusion for `subspaceSupport d.b W`, that is, second inputs. `zorn_no_thirteen_label_singular_four_output` is the exclusion for output factors. There activity is `polarOutputSupport d W`: labels with `zornPolar (d.c t) w ≠ 0` for some `w ∈ W`, and `W` is totally singular for the octonion norm. `zorn_singular_four_second_support_lower` and `zorn_singular_four_output_support_lower` are the corresponding intrinsic bounds thirteen.

## Corollary: no null input with five active labels

`zorn_no_null_input_five_active_labels` covers a length-eighteen decomposition and a nonzero first input `x` with `zornNorm x = 0`. It states `(activeLabels d x).card ≠ 5`, where `activeLabels d x` is the set of positions with `dot (d.a t) x ≠ 0`. The slice at `x` has rank four, so the second or the output coefficients of the five active labels span at most four dimensions, by Sylvester's inequality (`firstSlice_active_rank_lower`). Their annihilator, `labelKernel d.b S` or its polar analogue for outputs, has dimension at least four. It lies in the kernel of left multiplication by `x` or by `x̄`, which is four-dimensional and totally singular. Only the thirteen other labels can be active on it, contradicting the bound thirteen together with the exclusion in the corresponding mode. The other modes follow by the mode symmetries but are not stated separately.

