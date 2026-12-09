# Local maps and sparse inputs

[Lean source](../OctonionRank/LowerBound/FiveCircuitLocal.lean)

Translations between "an opposing input supported on one label among `L`" and the abstract zero-Gale-row conditions: `conicTermInput_single_of_sparse` (second-mode input with `β_t(y) = δ_{te}` on `L` gives `Pi.single e 1 ∈ range B`), `conicTermOutput_ker_coord_of_sparse` (an output covector `z` with `z(c_t) = δ_{te}` forces zero `e`-coordinate on `ker C`). `local_active_columns_surjective` and `local_active_inputs_injective` express "the active labels have full opposing rank" through `labelKernel = ⊥`. `polarOrthogonalIn W u = W ∩ u^⊥`; `polarOrthogonalIn_finrank` lowers the dimension by one when `u` pairs to one with some vector of `W`.
