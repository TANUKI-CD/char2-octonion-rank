# Entries of a cone-side dyad at a chart node

`dyad_chart_factors`: for vectors `u, v` (the two factors `s.x t`, `s.y t` of a dyad) whose polar entries `P_{ij} = u_i v_j + u_j v_i` are `P₀₁ = κ a`, `P₀₂ = P₁₃ = κ ξ`, `P₀₃ = κ ≠ 0`, `P₂₃ = 0`, one has `v₂ = ξ v₃`, `u₂ = ξ u₃`, `u₁ = ξ u₀ + a u₃` (characteristic two). This is the statement that the support plane of the dyad is spanned by `e = (1, ξ, 0, 0)` and `f = (0, a, ξ, 1)`, proved by three explicit polynomial identities (e.g. `(v₂ + ξ v₃) κ = v₃ (P₀₂ - κξ) + v₂ (P₀₃ - κ) + v₀ P₂₃`).

`RegularSide.ConeSide.node_entries`: for a cone side `s` with node data `N = h.nodes` (PairedQuadricConeSide: `N.w t` are the cone coordinates `(M₀₁, M₀₂, M₀₃, M₁₂)` of `polarPart (s.dyad t)`, and `N.L (N.w t)` is the diagonal of `s.dyad t`), at a label `t` with `N.w t 2 ≠ 0`, write `κ = N.w t 2`, `ξ = N.nx t`, `a = N.na t` (so `N.w t = κ (a, ξ, 1, ξ²)`, `node_point`). Then the dyad `D = s.dyad t` satisfies
`D₀₂ = ξ D₀₃`, `D₁₂ = ξ D₁₃`, `D₁₃ = ξ D₀₃ + a D₃₃`, `D₂₃ = ξ D₃₃`, `D₀₀ D₃₃ = D₀₃ (D₀₃ + κ)`,
`D₀₀ = κ (a α₀ + f₀(ξ))`, `D₃₃ = κ (a α₃ + f₃(ξ))`.
These are the entry relations of the written lift `κ (S e eᵀ + r e fᵀ + (r+1) f eᵀ + T f fᵀ)` with `S = a α₀ + f₀(ξ)`, `T = a α₃ + f₃(ξ)`, and orientation `r = D₀₃/κ` (`cone_polar_pair_exclusion.tex`, "The mixed-block equations"); the last-but-two relation is the rank-one condition `r² + r = S T`. Only these relations are used later, so the plane basis is never introduced in Lean.

[Written proof](../../proofs/cone_polar_pair_exclusion.pdf)
