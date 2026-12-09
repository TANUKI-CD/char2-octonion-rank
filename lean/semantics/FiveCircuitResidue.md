# Residue cancellation for a proportional class

[Lean source](../OctonionRank/LowerBound/FiveCircuitResidue.lean)

* `coordDotForm`: the coordinate dot product on `ι → F`. `coordDotForm_nondegenerate` says it is nondegenerate.
* `weighted_pairing_residue`. Take nonzero weights `κ`, and injective linear maps `β : Y → F^ι` and `γ : Z → F^ι` with `card ι ≤ dim Y + dim Z`, such that `Σ κ_t β(y)_t γ(z)_t = 0`. Let `g` annihilate the range of `β` and let `f` be orthogonal to the range of `γ`. Then `Σ κ_t⁻¹ f_t g_t = 0`.
* `zorn_class_residue`. Setup: twelve local labels `L` with trivial `b`- and `c`-kernels. Vectors `x₀, p, q`: `x₀ ≠ 0`, `p ∉ F·x₀`, `x₀` and `p` null, and `x₀ ⊥ p`. Labels outside `L` vanish at `x₀, p, q`. Every label of `L` vanishing at `x₀` and at `p` is nonzero at `q`. Conclusion: for every `g` in the annihilator of the range of `conicTermInput d L` and every `f` in the kernel of `conicTermOutput d L`, the sum over the class `{i ∈ L : α_i(x₀) = α_i(p) = 0}` of `α_i(q)⁻¹ f_i g(e_i)` vanishes. This is the residue hypothesis `hPair` of `four_circuit_radical_rank_counts` for one class.

[Written proof](../../proofs/five_circuit_compression.pdf) · [Written proof](../../proofs/null_radical_schur_obstruction.pdf)
