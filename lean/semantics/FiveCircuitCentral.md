# Nonsingular five-circuit radical: basic facts

[Lean source](../OctonionRank/LowerBound/FiveCircuitCentral.lean)

* `local_kernels_bot_of_regular`: if a nonnull `y` is killed by every label outside `L`, then `labelKernel d.b L = ⊥` and `labelKernel d.c L = ⊥`.
* For a `FiveFrame d E u v` whose radical `R = pairOrthogonal W u v` (with `W = labelKernel d.a E`) contains a nonnull vector:
  * `null_radical_exists`: `R` contains a nonzero null `x₀`.
  * `half_nonsingular_impossible`: no local label vanishes on `T_u`.
  * `label_nonzero_on_radical`: no local label vanishes on `R`.

[Written proof](../../proofs/five_circuit_compression.pdf)
