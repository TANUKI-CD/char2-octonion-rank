# Exceptional labels (cor:five, singular radical, steps A–E)

[Lean source](../OctonionRank/LowerBound/FiveCircuitExceptional.lean)

Assume `R` totally singular. `T_u = polarOrthogonalIn W u = R ⊕ ⟨u⟩` and `T_v` are the two totally singular three-spaces of `W` containing `R`.

* `exists_radical_label` (A): some local label vanishes on `R`; otherwise a generic `x ∈ R` is active on all thirteen local labels, contradicting the entirely active count.
* `radical_label_half` (B): such a label vanishes at `u` or at `v`; otherwise its kernel in `W` is a polar-zero three-space with a regular vector, needing thirteen labels with only twelve available.
* `half_unique` (C): at most one local label vanishes on `T_u` (twelve-label bound).
* `half_sparse` (D): a label `e` vanishing on `T_u` has an opposing input supported on `e` alone among the local labels in the second or in the output mode, by `zorn_twelve_label_singular_three_one_opposing_rank_at_most_seven` (Lemma `lem:concise`).
* `half_not_both` (E): not in both modes, by the zero full contraction of opposing kernels of a totally singular pencil (`zorn_pencil_opposing_kernels_contract_zero`).

[Written proof](../../proofs/twelve_singular_and_four_circuits.pdf)
