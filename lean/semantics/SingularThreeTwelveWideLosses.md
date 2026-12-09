# Gale losses of groups in the eleven-label case

[SingularThreeTwelveWideLosses.lean](../OctonionRank/LowerBound/SingularThreeTwelveWideLosses.lean).

The losses are those of SingularSixCircuitPoleBound for `B = localSecond d` and `C = localOutput d`:
- `galeLossB B J = dim(range B ∩ k^J)`;
- `galeLossC C J = dim(range outputEvaluation C ∩ k^J)`.

Results, all for eleven local labels and char 2:
- `stt_finrank_localKernel_b/c`: the common kernel of all local second (output) factors is the line `⟨e₆⟩` (`⟨e₇⟩`). The canonical annihilators bound it by these lines, and minimality supplies `e₆` / `e₇`. Hence `b = c = 7`.
- `stt_lossB_formula` and `stt_lossC_formula`: `galeLossB J + rank(b on the local labels outside J) = 7`, and the same for the output side.
- `stt_generic_group_point` (`F` infinite): there is a nonzero point of the plane at which exactly the labels of `J` vanish.
- `stt_group_sylvester`: `|J| ≤ galeLossB J + galeLossC J + 1`. At the generic point `x` of the line of `J`, the active labels are the local labels outside `J`, and `zornLeft x` has rank four. `firstSlice_active_rank_lower` (Sylvester for the first slice) gives `4 ≤ rank b_{I∖J} + rank c_{I∖J} - (11 - |J|)`. Both ranks are `7 - loss`. Every group is thus a pole or has slack.
- `stt_vanishing_le_seven`: at a nonzero point of the plane at most seven local labels vanish. The others are active at a nonzero null vector, and a null first slice needs at least four active labels.

[Written proof](../../proofs/singular_three_space_gale_poles.pdf)
