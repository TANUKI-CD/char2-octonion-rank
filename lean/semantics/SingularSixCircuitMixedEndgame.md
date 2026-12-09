# Pole-line charge count of the mixed case (pure combinatorics)

[Written proof](../../proofs/singular_six_circuit_supports.pdf)

`MixedLines γ β` packages:
- groups `G` with sizes `n`, defects `lB, lC` (total sizes `12`, sizes positive);
- `lB + lC ≤ n ≤ lB + lC + 1`, with total defects `∑ lB ≤ 5` and `∑ lC ≤ 6`;
- points `X`, with `V x` the groups vanishing at `x`;
- two points share at most one group, and every two groups meet at some point of `X`;
- base orders `sB, sC` with (pole groups at `x`) `≤ sB x + sC x + 1`, and the two jet bounds `2 ∑ C(s+1,2) ≤ d² + d + 2` with `d_B = 5 - ∑ lB`, `d_C = 6 - ∑ lC`.

This is exactly what the graded pole bound and the arrangement of SingularSixCircuitMixedCanonical supply. `mult x = ∑_{J ∈ V x} n J` counts the labels vanishing at `x`.

General lemmas:
- `poles_card`: `#poles + ∑ lB + ∑ lC = 12`.
- `charge_upper`: the total charge `∑_x ⌊|T x|²/4⌋` is at most `mixedChargeBound (∑ lB) (∑ lC)` when every point carries at most six pole lines.
- `charge_sixfold`, `charge_two_thirds`, `charge_along` are the three lower bounds of SingularSixCircuitPoleBound, specialized.
- `five_through_line`: fivefold points through one pole line number at most `(p-1)/4`.

`mixed_six_lines_false` covers the six-term `y₀`. Its hypotheses are `lB, lC ≤ 1`, no defects on singletons, the two pair conditions, at most three `G`-loss groups, and `mult ≤ 6`, `mult ≠ 5`. The cases:
- triple groups exist: there are no doubles, `t ≤ 3` triples, and all groups are poles. `t = 3` costs `12 > 11` along the triple lines. `t = 1, 2` have no fivefold points: a sixfold point costs `33 > 27` or `21 > 18`, otherwise two thirds per pair gives `30 > 27` or `19 > 18`.
- no triples: `∑ lB, ∑ lC ≤ 1` and `p = 12 - ∑ lB - ∑ lC`. A sixfold point costs `9 + 6(p-6)`. Otherwise two thirds per pair, with at most `2(∑ lB + ∑ lC)` fivefold points, beats `38, 33, 32, 27`.

`mixed_four_lines_false` covers the four-term `y₀`. Its hypotheses are `lB ≤ 1`, singletons without `G`-loss, no `F`-loss for groups of size at most two, and `mult ≤ 3`. Group sizes are then at most two with at most one double, and two thirds per pair gives `44 > 38` or `37 > 33`.

Proof notes:
- the fivefold count for `p ≤ 11` uses `≤ 2` fivefold points per pole double;
- `t = 3` uses the uniform along-lines bound;
- group sizes come from the defect bounds and Sylvester.
All numerical comparisons are checked by `norm_num` and `omega`.
