# Dimension bookkeeping for a side with dependent dyads

Module: [RegularTenFlatDims.lean](../OctonionRank/LowerBound/RegularTenFlatDims.lean). Part A of
the regular ten-label flat. The group note is
[RegularTenFlatIndependent.md](RegularTenFlatIndependent.md). The setting is a
`RegularSide s` (see [RegularTenFlatSide.md](RegularTenFlatSide.md)) whose ten dyads are assumed
linearly dependent (`hrel : ¬ LinearIndependent F s.dyad`). That assumption is the one Part A
refutes.

## General helpers

* `exists_dot_orthogonal`: a subspace of `F⁴` of dimension below 4 is killed by a nonzero
  covector.
* `altCoordinates` and `finrank_altSubmodule`: the alternating matrices are six-dimensional,
  with coordinates `(01, 02, 03, 12, 13, 23)`.
* `vecSqrt v` is a chosen coordinatewise square root over an algebraically closed field. The
  lemmas are `vecSqrt_sq`, `vecSqrt_ne_zero`, and `dot_vecSqrt_sq`. The last one says
  `(√v · x)² = ∑ vᵢ xᵢ²` in characteristic two, which is Frobenius additivity. Later modules
  reuse it (`RegularTenFlatCoords`, `RegularTenFlatDiagMinors`).

## Spans

* `dyadSpan` is the span `J` of the ten dyads, and `alt_le_dyadSpan` shows that it contains the
  alternating matrices.
* `polarSpan` is the span `U` of the ten polar parts. `polarSpan_eq_map` shows `U = polarPart(J)`.
* `finrank_polarSpan_add` is rank–nullity for `polarPart` restricted to `J`.
* `finrank_dyadSpan_le_nine`: dependent dyads span at most nine dimensions.
* `finrank_polarSpan_le_three`: then `dim U ≤ 3`, since the kernel contains the six-dimensional
  alternating space.
* `polarPart_ne_zero_of_three`: let `dim U = 3` and the factors be nonzero. Then no label is
  square. A square dyad is not alternating, so it would enlarge the polar kernel to dimension 7.
* `all_square_of_four`: four square labels force all ten to be square. This is
  `polar_mem_of_four` applied to `V = ⊥`.
* `not_all_square`: dependent dyads with nonzero factors cannot all be square. The diagonal map
  kills the alternating matrices, so the diagonals of `J` span at most `9 - 6 = 3` dimensions.
  Take `ν ≠ 0` orthogonal to them and `μ = √ν`. For a square label `y_t = c x_t` with `c ≠ 0`,
  the diagonal is `c x_t^[2]`, so `(μ·x_t)² = 0`. Thus `μ` kills every factor, and
  `(e_j, μ)` is a cross pair (`cross_pair_false`).

[Written proof](../../proofs/six_label_independence_and_maximal_flats.pdf)
