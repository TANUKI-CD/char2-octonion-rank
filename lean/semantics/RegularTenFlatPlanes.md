# Polar parts of dyads, support planes, and the cross pair

Module: [RegularTenFlatPlanes.lean](../OctonionRank/LowerBound/RegularTenFlatPlanes.lean).
Part A of the regular ten-label flat. The group note is
[RegularTenFlatIndependent.md](RegularTenFlatIndependent.md).
[Written proof](../../proofs/maximal_flat_polar_obstructions.pdf)

## Definitions

* `PairIndependent u v` for `u, v : Vec 4 F` says that some `2 × 2` minor
  `uᵢ vⱼ - uⱼ vᵢ` is nonzero. This is linear independence of the pair. In the later modules
  `PairIndependent (s.x t) (s.y t)` is the working definition of a *nonsquare* label.
* `dyadMatrix u v` is the matrix `(i, j) ↦ uᵢ vⱼ`. `RegularSide.dyad s t` is
  `dyadMatrix (s.x t) (s.y t)` by definition.

## Theorems

* `pairIndependent_of_not_proportional`, `.left_ne_zero`, `.right_ne_zero`, `.symm`, and
  `.not_proportional` are the elementary dictionary between minors and proportionality.
* `PairIndependent.exists_dual`: there is `z` with `u·z = 1` and `v·z = 0`.
* `polarPart_dyadMatrix_isAlt`: in characteristic two the polar part of a dyad is alternating.
* `dot_mulVec_polarPart`: `(u ∧ v) z = (v·z) u + (u·z) v`.
* `proportional_of_polarPart_eq_zero` and `polarPart_ne_zero_of_pairIndependent`: for `u ≠ 0`,
  the polar part vanishes exactly when `v = c u`. So a square label is one whose factors are
  proportional.
* `mem_span_of_polarPart_eq`: let `u ∧ v = c (e ∧ f)` with `u, v` independent. Then `u` and `v`
  lie in `span{e, f}`. Apply both sides to the dual vectors of `(u, v)`.
* `dyadMatrix_not_alt`: a dyad of two nonzero vectors is not alternating. Its polar part would
  vanish, so `v = c u`, and then the diagonal `c uᵢ²` is nonzero somewhere.
* `RegularSide.cross_pair_false` (the cross pair): let `l, m` be independent covectors with
  `(l·x_t)(m·y_t) = 0` for all ten labels. This contradicts the side hypotheses. The functional
  `M ↦ lᵀ M m` kills every dyad. It takes the value 1 on the alternating matrix `u ∧ w`, where
  `u, w` are the dual vectors with `l·u = 1`, `m·u = 0`, `m·w = 1`, `l·w = 0`. This contradicts
  `exists_functional_dyad_ne_zero` (see [RegularTenFlatSpan.md](RegularTenFlatSpan.md)).

## Remarks

`l` and `m` are covectors applied by `dot`. Their order matters: `l` tests the first factor `x`
and `m` tests the second factor `y`.
