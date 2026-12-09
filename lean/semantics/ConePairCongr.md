# Congruences preserving the cone normal form

`coneZ p q r s ν e₀₀ e₀₁ e₁₀ e₁₁` is the matrix `[[P, E], [0, ν adj(P)ᵀ]]` in `2 × 2` blocks, `P = [[p, q], [r, s]]`, `E = [[e₀₀, e₀₁], [e₁₀, e₁₁]]`. Such matrices preserve `H = ⟨e₀, e₁⟩` and the pencil spanned by `e₀ ∧ e₁` and `e₀ ∧ e₂ + e₁ ∧ e₃`, hence the cone space `{M₂₃ = 0, M₀₂ = M₁₃}` (its Pfaffian orthogonal). `coneZ_embedCone` computes their action on cone coordinates: `Z (embedCone w) Zᵀ = embedCone (coneMap … w)` with
`a' = Δ a + (r e₀₀ + s e₀₁ + p e₁₀ + q e₁₁) b + (r e₀₁ + p e₁₁) c + (s e₀₀ + q e₁₀) d`, `b' = ν (Δ b + p r c + q s d)`, `c' = ν (p² c + q² d)`, `d' = ν (r² c + s² d)`, `Δ = q r + p s`
(characteristic two). `coneZ_det`: `det Z = (ν Δ)²`; `coneZ_isUnit` for `ν, Δ ≠ 0`.

`RegularSide.ConeSide.congr_cone`: the congruent side `s.congr Z` (dyads `Z D Zᵀ`, PairedQuadric/RegularTenFlat `congr`) is again a cone side; `congr_cone_w`: its node coordinates are `coneMap … (w_t)`.

`ConeNodes.span_w` (the ten node coordinates span `F⁴`, from `indep`), `ConeNodes.ext_of` (node data with equal `w`, `L` are equal).

`chartZ γ = coneZ γ 1 1 0 1 0 0 0 0` realizes the ruling-chart change `ConeNodes.chartLin γ` (`coneMap_chart`), and `ConeSide.chart_nodes`: the node data of `s.congr (chartZ γ)` is exactly `h.nodes.transform γ` (the diagonal map is identified by uniqueness of a linear map on the spanning nodes, after computing the diagonal of `Z D Zᵀ`). Hence the chart properties delivered by `exists_chart_graph` for `h.nodes.transform γ` hold for an actual congruent side, which is needed because the final argument uses the dyad entries themselves, not only the node data.

[Written proof](../../proofs/regular_pencil_paired_quadrics.pdf)
