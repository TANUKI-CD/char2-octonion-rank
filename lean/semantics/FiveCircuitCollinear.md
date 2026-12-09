# Collinear central forms

[Lean source](../OctonionRank/LowerBound/FiveCircuitCollinear.lean)

* `span_pair_pencil`: let `x ≠ 0` and `p` be null with `x ⊥ p`, and let `q` satisfy `x ⊥ q` and `polar(p, q) ≠ 0`. Then `span{x, p}` is two-dimensional and totally singular. It lies in any submodule containing `x` and `p`, and it is killed by every form killing `x` and `p`.
* `FiveFrame.mem_span_of_two_vanish (h12)`: two distinct local labels have a common kernel in `W` of dimension at most 2. Otherwise a three-space would be supported on 11 labels.
* `FiveFrame.hyper_pair (h12)`: for a central label `j` (nonsingular radical, null `x₀ ∈ R`), there is a null pair `p, q ∈ W ∩ ker α_j` with `polar(p, q) = 1`. Every other central label vanishes at exactly one of `p`, `q`.
* `FiveFrame.central_pencil (h12)`: all labels `t ∉ E` with `α_t(x₀) = 0` vanish on one two-dimensional totally singular `P ≤ W` with `x₀ ∈ P`. Proof:
  * Fix a central `i`. Suppose both classes are nonempty, `l` with `α_l(p) ≠ 0` and `k` with `α_k(q) ≠ 0`.
  * A fourth central label `m` (which exists by `central_ge_four`) gives three central labels on one pencil `⟨x₀, p⟩` (or `⟨x₀, q⟩`).
  * Two of these three lie on a common pencil with the off-pencil label, by `hyper_pair` at that label. That pencil must equal `⟨x₀, p⟩` by `mem_span_of_two_vanish`, which is a contradiction.
* `FiveFrame.central_pencil_support (h12)`: with a nonsingular radical there is such a `P` with `(subspaceSupport d.a P).card ≤ 9`, since `P` is supported on the non-central local labels.

[Written proof](../../proofs/five_circuit_compression.pdf)
