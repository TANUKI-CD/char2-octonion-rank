# Complementary polar planes

Module: [RegularTenFlatComplementary.lean](../OctonionRank/LowerBound/RegularTenFlatComplementary.lean).
This module is used by Part A (dependent dyads,
[RegularTenFlatIndependent.md](RegularTenFlatIndependent.md)) and by Part B (polar
classification, [RegularTenFlatPolarClass.md](RegularTenFlatPolarClass.md)).

## Helpers

* `polarPart_plucker`: the polar part `P` of any dyad satisfies the Plücker relation
  `P₀₁P₂₃ + P₀₂P₁₃ + P₀₃P₁₂ = 0` in characteristic two. This is the vanishing of the Pfaffian on
  decomposable bivectors. `altPf` in `RegularTenFlatPolarBasic` names the same expression.
* `RegularSide.polar_two_subspaces_false`: suppose each of the ten polar parts lies in `V₁` or in
  `V₂`, and each `Vᵢ` misses at least one polar part. This is impossible. By the four-label
  rule each `Vᵢ` holds at most three labels, and `3 + 3 < 10`.
* `alt_ext`, `isAlt_smul`, `isAlt_add`, and `dyad_eq` are bookkeeping.

## `complementary_canonical_structure`

Hypotheses: `CharP F 2`, `IsAlgClosed F`, and `dim U ≤ 3` (`U = polarSpan`). There are two
labels `a, b` with `x_a = e₀`, `y_a = e₁`, `x_b = e₂`, `y_b = e₃`, where `eᵢ = Pi.single i 1`.
So the two polar planes `span{e₀,e₁}` and `span{e₂,e₃}` are complementary, already in coordinates.
Dyad independence is not assumed.

Conclusion: `dim U = 3`. There are also `r₀₂, r₀₃, r₁₂, r₁₃` with `δ = r₀₂r₁₃ + r₀₃r₁₂ ≠ 0` and
the following property. Every nonsquare label `u` (`PairIndependent (x u) (y u)`) has both
factors in the plane

`⟨(l, 0, m r₁₂, m r₁₃), (0, l, m r₀₂, m r₀₃)⟩`

for some `(l, m) ≠ (0, 0)`.

Proof. Write `ω_t` for the polar parts.
1. If every `ω_t` lies in `span{ω_a, ω_b}`, the Plücker relation gives `αβ = 0` for
   `ω = α ω_a + β ω_b`. So every label lies in one of two lines. This contradicts
   `polar_two_subspaces_false`.
2. Otherwise some `ω_r` is outside. Then `U = span{ω_a, ω_b, ω_r}` has dimension 3, and every
   `ω_u` has mixed entries `(02, 03, 12, 13)` equal to `c_u` times those of `ω_r`. The `r`'s
   form the mixed `2 × 2` block. `δ` is its determinant.
3. If `δ = 0`, subtract the `a` and `b` components from `ω_r` to get a mixed `B`. The Plücker
   relation then gives `ω_u ∈ span{ω_a, B}` or `ω_u ∈ span{ω_b, B}`, again two subspaces.
4. If `δ ≠ 0` and `ω_u 0 1 = l² ≠ 0`, put `μ = c/l`. Then `ω_u` equals the polar part of
   `(l,0,μr₁₂,μr₁₃) ∧ (0,l,μr₀₂,μr₀₃)`, and `mem_span_of_polarPart_eq` puts both factors in
   that plane. If `ω_u 0 1 = 0`, then `c = 0`, and the factors lie in `span{e₂, e₃}`. That is
   the plane `l = 0, m = 1`.

These are the planes `S_(l:m)` of the written complementary normal form, with the general
nondegenerate block `r`.

## `equal_blocks_dyad_zero` and `complementary_canonical_false`

`equal_blocks_dyad_zero`: for any `x, y` in one plane of this family, the mixed-block functional

`f(M) = r₁₃ M₂₀ + r₀₃ M₂₁ - r₁₂ M₀₃ - r₀₂ M₁₃`

vanishes on `x yᵀ`.

`complementary_canonical_false`: two labels with coordinate factors as above are impossible for
dependent dyads with nonzero factors. By `finrank_polarSpan_le_three` and
`polarPart_ne_zero_of_three` (see [RegularTenFlatDims.md](RegularTenFlatDims.md)), `dim U = 3`
and every label is nonsquare. So `f` kills all ten dyads. But `f` takes the value `δ ≠ 0` on the
alternating matrix with entries `r₀₃` at `(0,3)` and `r₁₃` at `(1,3)`, which contradicts
`exists_functional_dyad_ne_zero`.

[Written proof](../../proofs/six_label_independence_and_maximal_flats.pdf)
