# Exclusion of two paired cones

`RegularSide.cone_cone_pair_false [CharP F 2] [IsAlgClosed F] (hp : HodgePaired s₁ s₂) (h₁ : s₁.ConeSide) (h₂ : s₂.ConeSide) : False`.

Meaning: `ConeSide` (PairedQuadricConeSide) says the side has ten linearly independent dyads with nonzero factors, a four-dimensional polar span, and every polar part `x yᵀ + y xᵀ` in the cone normal form `M₂₃ = 0`, `M₀₂ = M₁₃`, i.e. the polar span is the cone space and its Pfaffian quadric is a quadric cone (`ConePolar`, obtained from `exists_side_normal_form`). `HodgePaired` is the Hodge-type pairing of the two off-diagonal sides of the regular ten-label flat, closed under congruence of either side. The theorem formalizes the main theorem of `cone_polar_pair_exclusion.tex` ("the two projected polar images cannot both be quadric cones"), case (i) of `RegularTenFlatNoFourDimSide`; it has the shape requested by the PairedQuadric assembly. It is neither weaker nor stronger than the written statement: both sides are assumed to be cones in normal form, everything else (alignment of the cones, chart, pairing structure) is derived.

`exists_node_map`: the cone coordinates of the second side are `Pm (w¹_t)` for a linear automorphism `Pm` (both are injective images of the common quotient `W`; `factor_cross` with `coneCoords ∘ polarPart`).

Assembly: choose a ruling chart `γ` for the first side (`exists_chart_graph`) and replace `s₁` by `s₁.congr (chartZ γ)` (`chart_nodes`, `HodgePaired.congr_left`); `Pm` is a similitude of the cone (`similitude`); realize `Pm⁻¹` by a cone-preserving congruence of the second side (`exists_coneZ_of_similitude`, `congr_cone`, `HodgePaired.congr_right`), so that both sides have the same node coordinates; conclude with `cone_cone_aligned_false`.

Modules (dependency order): ConePairTransfer, ConePairNode, ConePairFinal, ConePairCompare, ConePairAligned, ConePairCongr, ConePairPencil, ConePairAlign, ConePairMain. `#print axioms` gives only `propext`, `Classical.choice`, `Quot.sound`.

[Written proof](../../proofs/cone_polar_pair_exclusion.pdf) · [Written proof](../../proofs/regular_pencil_paired_quadrics.pdf)
