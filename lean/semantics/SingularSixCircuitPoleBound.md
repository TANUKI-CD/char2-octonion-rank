# Interface and combinatorics for the graded pole-arrangement bound

`ZornGradedPoleBound F` is a Prop stating the graded pole-arrangement conclusions for a weighted factorization `zornLeft (W x) = C ∘ diag(α(x)) ∘ B` on the canonical totally singular three-space. It assumes ranks `b = 7`, `c ≥ 7` with `b+c = r+3`. Groups are classes of proportional restricted forms (`formGroups`). The defects are `galeLossB B J = dim(im B ∩ k^J)` and `galeLossC C J = dim(im Cᵀ ∩ k^J)`. Pole groups are those with `galeLossB + galeLossC + 1 = |J|`, and `poleCountAt` counts the pole groups vanishing at a point. The conclusion has three parts:
- the defect sums leave nonnegative degrees `d_B = b-2-a_B` and `d_C = c-2-a_C`;
- for every finite set of pairwise non-proportional nonzero points there are base orders whose sum is at least the number of pole lines through the point minus one;
- the jet counts are bounded: `2∑ C(s+1,2) ≤ d²+d+2`.

**It is proved.** `stt_zorn_graded_pole_bound [Infinite F] : ZornGradedPoleBound F` (SingularThreeTwelveGaleSeven) splits on `c = 7` (`stt_zorn_graded_pole_bound_seven`) and `c = 8` (`zorn_graded_pole_bound_eight`, SingularSixCircuitGalePoleProof). The mixed-rank exclusion uses the detailed form with the per-group Sylvester bounds.

The combinatorial lemmas:
- `pole_cross_pairs_counted` and `pole_inner_pairs_counted` count line pairs at their unique meeting points;
- `pole_charge_lower_with_sixfold` gives the bound `9+6(p-6)` at a sixfold point, using `⌊(j+k)²/4⌋ ≥ jk`;
- `pole_charge_lower_along_lines` gives the bound along a set of lines (used for three triple groups);
- `pole_charge_two_thirds` gives the two-thirds-per-pair bound.
They are used in SingularSixCircuitMixedEndgame.

[Written proof](../../proofs/singular_six_circuit_supports.pdf) · [Written proof](../../proofs/singular_three_space_gale_poles.pdf)
