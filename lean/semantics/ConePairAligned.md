# Paired cone sides with aligned node coordinates

`RegularSide.cone_cone_aligned_false`: let `F` be algebraically closed of characteristic two, `hp : HodgePaired s₁ s₂`, `h₁ : s₁.ConeSide`, `h₂ : s₂.ConeSide` (both sides have independent dyads, nonzero factors, four-dimensional polar span, and all polar parts in the cone normal form `M₂₃ = 0`, `M₀₂ = M₁₃`), with equal node coordinates `h₂.nodes.w t = h₁.nodes.w t` for all ten labels, and with the first node data in a ruling chart (`α₃ ≠ 0`, all nodes finite, distinct ruling parameters, `A(z) = 0 → B(z) ≠ 0`). Then `False`.

Steps:
1. `compare_last` gives `D²₃₃ = D¹₃₃` at every node. With `node_entries` (same `ξ`, `a` on both sides because the node coordinates agree), `D²₂₃ = ξ D²₃₃ = D¹₂₃` and `D²₀₂ + D²₁₃ = a D²₃₃ = D¹₀₂ + D¹₁₃`.
2. `pair_transfer` turns these label-wise equalities into `(Ψ M)₂₃ = M₂₃` and `(Ψ M)₀₂ + (Ψ M)₁₃ = M₀₂ + M₁₃` for all alternating `M`, and `pairing_block` gives the block form of `Y`.
3. With that block form, the four mixed entries `(Ψ M)_{ij}` (`i ∈ {0,1}`, `j ∈ {2,3}`) of an alternating `M` are `c · mixedPhi Y i j M`, an explicit linear expression in `M₂₃, M₁₃, M₀₃, M₁₂, M₀₂` (`hodgePsi_altOf_entry`); this is the action `X ↦ G Xᵀ Gᵀ` plus the fixed contribution `E·M₂₃` of the lower pure generator. `pair_factor` then gives a linear `K` with `mixed(D²_t) = c·mixedPhi(D¹_t) + K(embedCone (w_t))` at every label.
4. At each node, substituting the entry relations and dividing by `κ = w_t 2`, the contractions with `(ℓ_i u_j)` and `c (ℓ_i m_j)` (`ℓ = (ξ,1)`, `u = c(Y₀₃, Y₁₃)`, `m = (ξY₀₃ + Y₀₂, ξY₁₃ + Y₁₂)`) are exactly hypotheses (ii), (iii) of `cone_pair_final`, and the rank-one relation gives (i). The certificates are explicit `linear_combination`s.

Quantifiers: all ten labels are used (`pair_transfer`, `pair_factor` use every label; the polynomial steps use all ten distinct ruling parameters). No label is at infinity because the chart hypotheses say all nodes are finite.

[Written proof](../../proofs/cone_polar_pair_exclusion.pdf)
