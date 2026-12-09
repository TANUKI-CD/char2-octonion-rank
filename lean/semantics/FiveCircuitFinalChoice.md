# The labels j, k of thm:no-five

[Lean source](../OctonionRank/LowerBound/FiveCircuitFinalChoice.lean)

At a nonzero `x ∈ R` (where `λ(x) = 0` by `thm:lambda`), `u₀ = L̄_x p` and `φ = q L̄_x`. Facts: `e2_u0` (`β_{e₂}(u₀) = 0`), `e1_phi` (`φ(c_{e₁}) = 0`), `u0_ne_zero`, `phi_ne_zero`, `regular_in_hyper` (the hyperplane `H` of a core label `i` contains `h` and `x+h` of norm one).

`no_axis_input` / `no_axis_output`: no nonzero input of `U` is supported on `i` alone among the core labels, and `φ` does not kill all core columns except `c_i`. Proof: an input killed by `P L_w` is a multiple of `L̄_w p`, and evaluating `β_{e₂}` at two regular points `h, x+h` of `H` gives the contradiction. `phi_slice_u0` is `v₀ A_w u₀ = 0` on `W`. `exists_jk` chooses distinct `j, k ≠ i` with `β_j(u₀) ≠ 0`, `φ(c_k) ≠ 0`; the case of a common pair `{i, ℓ}` is excluded because `α_i, α_ℓ` are not proportional on `W` (twelve-label bound).

[Written proof](../../proofs/five_circuit_compression.pdf)
