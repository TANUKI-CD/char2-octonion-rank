# Abstract label counts

[Lean source](../OctonionRank/LowerBound/FiveCircuitSchurCount.lean)

`schur_input_residue`, `schur_output_residue`: residues at an inactive label from the order-one identities. `schur_count_input`: all inactive labels with input-side zero Gale rows, `C ∘ D_a` surjective, and `ker G0 ⊆ im A0` give `rank G0 + 2 dim Y ≤ 2(dim ker C + rank A0) + #inactive`. `schur_count_output`: all inactive labels with output-side zero Gale rows, `D_a ∘ B` injective, and `ker A0 ⊆ im G0` give `rank(G0 ∘ C ∘ D_a) ≤ 2(dim ker C - dim ker A0)`.

[Written proof](../../proofs/null_radical_schur_obstruction.pdf)
