# The graded pole bound for opposing ranks seven and eight

`zorn_graded_pole_bound_eight [Infinite F] α hα B C hFactor (hb : finrank B.range = 7) (hc : finrank C.range = 8) hbc` proves the conclusion of `ZornGradedPoleBound` (SingularSixCircuitPoleBound) in the case `c = 8`. `zorn_graded_pole_bound_eight_detailed` adds, for every group `J ∈ formGroups α`, the Sylvester bounds `galeLossB B J + galeLossC C J ≤ |J| ≤ galeLossB B J + galeLossC C J + 1`. A group is a pole (`IsPoleGroup`) exactly when the upper bound is attained. [Written proof](../../proofs/singular_six_circuit_supports.pdf)

The hypotheses are: arbitrary label type `ι` with nonzero restricted forms `α`, the factorization of left multiplication on `W = ⟨e₀,e₁,e₂⟩` through `diag α(x)`, ranks `7` and `8`, and `b + c = |ι| + 3` (so `|ι| = 12`). Its conclusions are:
- `∑ lossB + 2 ≤ 7` and `∑ lossC + 2 ≤ 8`;
- for every finite set of pairwise non-proportional nonzero points there are base orders `s_B, s_C` with `poleCountAt ≤ s_B + s_C + 1`;
- `2 ∑ C(s+1,2) ≤ d² + d + 2` with `d_B = 5 - ∑ lossB` and `d_C = 6 - ∑ lossC`.

The proof applies `gale_degree_assembly` and `gale_pole_charge_bound` to the Zorn data of SingularSixCircuitGaleOctonion. It translates the defects with SingularSixCircuitGaleTranslate. `gale_B_kills_e6`, `galeBm_range_eq`, and `galeBm_injective` normalize `B`, and `outputEvaluation_eq_transpose` identifies `galeLossC` with the transpose side. The axioms are the standard three. The case `c = 7` is `stt_zorn_graded_pole_bound`, with the same Prop.
