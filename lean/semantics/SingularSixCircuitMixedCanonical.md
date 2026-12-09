# Exclusion of the mixed opposing ranks

`zorn_canonical_mixed_six_circuit_false [CharP F 2] [IsAlgClosed F] (h5 : ZornNoFiveCircuit F) d S hS (hW : labelKernel d.a S = ⟨e₀,e₁,e₂⟩) (hb : rank d.b(univ\S) = 7) (hc : rank d.c(univ\S) = 8) : False`.

`zorn_no_mixed_singular_six_circuit [CharP F 2] [IsAlgClosed F] (h5 : ZornNoFiveCircuit F) : ZornNoMixedSingularSixCircuit F`. This is the general form, via `zorn_transport_singular_three_to_canonical`, which preserves the ranks of all three families on every label set.

`ZornSingularThreeUsesTwelve` is a theorem (`zorn_singular_three_uses_twelve`), so the only hypothesis is five-wise independence. [Written proof](../../proofs/singular_six_circuit_supports.pdf)

Proof outline:
1. The local labels are `univ \ S`, twelve of them. `y₀` comes from `zorn_singular_six_circuit_second_missing_input`. It is a multiple of `e₆` and has 4 or 6 active labels in `S`. The kernels have `k_b(L) = 1` and `k_c(L) = 0`.
2. `zorn_graded_pole_bound_eight_detailed` is applied to `localForm d`, `localSecond d`, `localOutput d` (`local_factorization`). It gives the per-group Sylvester bounds, the defect sums, and the base orders for every finite point set.
3. The point set is `stt_form_arrangement` applied to all groups: one normalized common zero for each pair of groups. Two of these points share at most one group, and every pair of groups meets at one of them.
4. These data form a `MixedLines`. The group facts come from SingularSixCircuitMixedFacts, MixedLossPairs, and MixedGroups. The multiplicity at a point is `12 - activity`.
5. `mixed_four_lines_false` gives the contradiction for a four-term `y₀`, and `mixed_six_lines_false` for a six-term `y₀`.

Pole-count convention: a pole line is a group with `lB + lC + 1 = |J|`, counted once regardless of the number of proportional labels in it.
