# Elementary facts of the mixed-rank case

Setting (section `Mixed`):
- `S` is a six-label circuit of first coefficients with `canonicalLocal d = univ \ S`;
- the missing second line `y₀` is nonzero and null, is killed by every label outside `S`, and is a multiple of `e₆` (`hy0c`).

Facts:
- `zorn_local_second_loss_card`: a two-dimensional space of second inputs surviving `L \ J` forces `|J| ≥ 2`. Its support has at most `|S| + |J|` labels and at least eight are needed.
- `mixed_six_output_loss` (six-term `y₀`, `k_c(L) = 0`, `|J| ≤ 4`): `k_c(L\J) ≤ 1`, and `k_c(L\J) = 0` when `|J| = 1`. Such covectors lie in the vector space of covectors, and their contraction with `y₀ = e₆` vanishes (`zorn_e6_contraction_zero`). By `zorn_circuit_contraction_all_or_none` they vanish on all circuit labels or on none. Two independent ones give a nonzero one killing the circuit. It would be a null output covector on at most four local labels, contradicting `mixed_six_no_short_output`. In the singleton case the support would be `S` plus one label, activity seven.
- `mixed_point_activity`, `mixed_six_point_not_four`, `mixed_four_point_activity`: a point `W x` has activity `≥ 4`, `≠ 5`, `≠ 7`. In the six-term case the activity is not four (short-six disjointness against `y₀`). In the four-term case it is at least nine (activities 4, 6, and 8 contradict the disjoint-support lemmas against the four-term `y₀`).
- `scalarPairingSpace` (dimension `≤ 4`) and `exists_ne_zero_ker_functional` are linear-algebra helpers.

[Written proof](../../proofs/singular_six_circuit_supports.pdf)
