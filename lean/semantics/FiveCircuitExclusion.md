# Five-label dependences (conditional final theorems)

[Lean source](../OctonionRank/LowerBound/FiveCircuitExclusion.lean)

All statements are over `[Field F] [CharP F 2] [IsAlgClosed F]`, for length-eighteen decompositions `d` of the Zorn tensor. `ZornNoFiveCircuit F` literally says that every five first coefficient vectors are linearly independent (`finrank (labelSpan d.a S) = 5` for every five-label `S`). So proportional labels count as dependences. `ZornNoFourCircuit` is never needed.

* `ZornFiveCircuitRadicalSingular F`: for every five-label `E` with `finrank (labelSpan d.a E) ≠ 5`, every `r ∈ labelKernel d.a E` that is polar-orthogonal to all of `labelKernel d.a E` is null.
* `zorn_no_five_circuit_of_radical_singular (h13) (h12) (hRad) : ZornNoFiveCircuit F`. This is the singular-radical branch of `cor:five` plus the compression theorem, proved in full.
* `ZornFiveCircuitNullPencil F`: for every such `E`, every two-dimensional totally singular `P ≤ labelKernel d.a E` has `10 ≤ (subspaceSupport d.a P).card`.
* `zorn_five_circuit_radical_singular (h13) (h12) (hPen) : ZornFiveCircuitRadicalSingular F`. This is the nonsingular-radical branch, reduced to the null-pencil residual. It works through `FiveFrame.central_pencil_support`.
* `zorn_no_five_circuit_of_null_pencil (h13) (h12) (hPen) : ZornNoFiveCircuit F`.

**Weaker than the target.** `hPen` is a hypothesis of this module. It is proved from `h13` and `h12` as `zorn_five_circuit_null_pencil` (`FivePencilExclusion.md`), and unconditionally as `zorn_five_circuit_null_pencil_unconditional` (`FivePencilNoFiveCircuit.md`). It is exactly the configuration with four or five central labels: a totally singular pencil inside a five-circuit annihilator, supported on 8 or 9 labels. By `zorn_two_subspace_support_lower`, the support is always at least 8. Axioms of `zorn_no_five_circuit_of_null_pencil`: `propext`, `Classical.choice`, `Quot.sound`.

[Written proof](../../proofs/five_circuit_compression.pdf)
