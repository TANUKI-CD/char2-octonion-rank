# Four-label circuits with totally singular radical

[FourCircuitSingularRadical.lean](../OctonionRank/LowerBound/FourCircuitSingularRadical.lean) proves `four_circuit_singular_radical_impossible`. Given both premises, a length-eighteen decomposition `d`, and four labels `S` of first rank three whose radical `fourCircuitRadical d S` is totally singular (`∀ r ∈ R, zornNorm r = 0`), it derives `False`.

The Lean proof does not use the equality case of the second-order Schur identity or group residues. It proceeds as follows:

1. Fix `t ∉ S` and the radical plane `P = R ⊓ K_t`, which has dimension two by `four_circuit_single_kernel_facts`. The group `G` of `t` is the set of labels `s ∉ S` vanishing on `P`. It contains `t`.
2. A generic point `x` of `P` activates every label outside `S ∪ G` (`exists_pencil_input_realizing_support`). It is nonzero by the two-space support bound, null because `R` is totally singular, and orthogonal to `W`.
3. If `G = {t}`, `four_circuit_single_kernel_all_active_impossible` applies.
4. If `G = {t,s}`, the annihilator `U_ts` of `S ∪ {t,s}` contains `P`, so `dim (U_ts ⊔ R) ≤ 4`. It is polar-zero, hence a totally singular three-space on exactly twelve labels, and the formal concise lemma gives a sparse opposing input. `four_circuit_single_kernel_one_inactive_impossible` with `j = s` applies.
5. If `G` contains `t, s, s'`, the three annihilators `U_ts, U_ts', U_ss'` all contain `P` and are totally singular on twelve labels. Choose null `e₁ ∈ U_ts`, `e₂ ∈ U_ts'`, and `e₃ ∈ U_ss'` not killed by the third label. Suppose two of them, say `e, e'`, are orthogonal. Then `P ⊔ ⟨e⟩ ⊔ ⟨e'⟩` is a totally singular four-space inside the annihilator of the circuit with one label of the group (`four_circuit_singular_radical_orthogonal_nulls_impossible`). That annihilator has support thirteen, against the bound fourteen from the thirteen-label premise. So the three null vectors are pairwise non-orthogonal, which `four_circuit_three_nulls_some_orthogonal` excludes.

The facts that no label vanishes on `R` and that the full forms are projectively distinct appear as `four_circuit_label_nonzero_on_radical` and `four_circuit_extended_annihilator_finrank`. This file proves the case exclusion only.

[Written proof](../../proofs/twelve_singular_and_four_circuits.pdf)
