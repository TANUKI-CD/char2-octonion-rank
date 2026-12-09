# Pointwise base orders of the primitive Gale vectors

[Written proof](../../proofs/singular_six_circuit_supports.pdf)

`gale_pointwise_orders` (G3) assumes the factorization `K̂ = h f q` of the cleared matrix, with `h = c₀ ∏_{j ∈ N} ell_j`, where `N` is a set of groups and `c₀ ≠ 0`, and a frame at a point `x`. It produces orders `s_f, s_q` such that every coordinate of `f` vanishes to order `s_f` at `x`, every coordinate of `q` to order `s_q`, and `#{j ∉ N : ell_j(x) = 0} ≤ s_f + s_q + 1`. In the application `N` is the set of groups with zero residue, so the left side counts the pole lines through `x`.

Proof. `exists_vector_order` picks for each vector the minimal order, attained at some coordinate. `lineAvoid` and `lineRestrict_groupForm` choose a general line through `x` on which each group form through `x` has order exactly one. On that line the generic Gale matrix `Gᵀ D⁻¹ F` has a pole of order at most one (only one inverse group form vanishes on each term). Clearing gives `ord(K̂) ≥ #(pole lines through x) - 1`, while `ord(h f q) = s_f + s_q` along the line. `eq_linForm_of_isHomogeneous_one` identifies degree-one homogeneous polynomials with `linForm`.
