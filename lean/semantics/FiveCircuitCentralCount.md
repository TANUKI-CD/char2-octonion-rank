# At most three central labels are impossible

[Lean source](../OctonionRank/LowerBound/FiveCircuitCentralCount.lean)

Setting: a `FiveFrame d E u v` with `W = labelKernel d.a E` and radical `R`.

* `active_radical_eq`: for `x ∈ W`, the active labels of `x` are the local labels `t ∉ E` with `α_t(x) ≠ 0`.
* `sylvester_kernels`: for a nonzero null `x`, `16 ≤ 4 + |act x| + dim ker b(act x) + dim ker c(act x)`.
* `no_central_impossible`: a nonzero null `x₀ ∈ R` at which no local label vanishes is impossible. The proof is the cleared radical count with `h = 5`.
* `central_ge_four (h12) (fr) (hNS) (hx₀R) (hx₀) (hx₀0)`. Assume `R` contains a nonnull vector, and let `x₀ ∈ R` be nonzero and null. Then at least four local labels vanish at `x₀`. The proof works on the hyperplane `H = W ∩ ker α_j` of one central label `j`, with a null pair `p, q` in `H`:
  * Every other central label vanishes at exactly one of `p`, `q`. "Not both" holds because `H = ⟨x₀, p, q⟩` would be supported on 11 labels. "At least one" holds because otherwise a polar-zero pencil with a nonnull vector would be supported on 11 labels.
  * The two class residues cancel by `zorn_class_residue`.
  * `four_circuit_radical_rank_counts` with `h = 4`, together with `sylvester_kernels`, then excludes `δ = 1, 2, 3`.

[Written proof](../../proofs/five_circuit_compression.pdf) · [Written proof](../../proofs/null_radical_schur_obstruction.pdf)
