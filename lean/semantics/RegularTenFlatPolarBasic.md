# Basic facts for a side with independent dyads

Module: [RegularTenFlatPolarBasic.lean](../OctonionRank/LowerBound/RegularTenFlatPolarBasic.lean).
This is the first module of Part B (polar classification). The group note is
[RegularTenFlatPolarClass.md](RegularTenFlatPolarClass.md). Most statements here assume
`hind : LinearIndependent F s.dyad`. That is the output of Part A
(`RegularSide.dyad_linearIndependent`, see
[RegularTenFlatIndependent.md](RegularTenFlatIndependent.md)).

## The Pfaffian

* `altPf M = M₀₁M₂₃ + M₀₂M₁₃ + M₀₃M₁₂` is the Pfaffian of an alternating `4 × 4` matrix in
  characteristic two. It reads only the upper entries.
* `altPf_polarPart_dyad`: it vanishes on every polar part of a dyad (decomposable bivectors).
* `pfPolarForm` is the polar bilinear form of the Pfaffian in the coordinates
  `(01, 02, 03, 12, 13, 23)`, which pairs complementary index pairs. `pfPolarForm_nondegenerate`
  shows it is nondegenerate.
* `pfCoordinates` reads off those six coordinates.
* `finrank_le_three_of_altPf_zero`: a subspace `V` of alternating matrices on which `altPf`
  vanishes has dimension at most 3. `V` is totally isotropic for the polar form, since
  `Pf(M+N) - Pf(M) - Pf(N)` is the polar form. So `dim V ≤ 6 - dim V`.

## Independent dyads

* `coeff_eq_zero_of_alt`: let a combination `∑ c_t dyad_t` be alternating and let six
  coefficients vanish. Then `c = 0`. The alternating matrix is `A v = ∑ α_t(v) dyad_t`, and
  independence gives `c_t = α_t(v)`. The six-label hypothesis `six` then gives `v = 0`.
* `coeff_eq_zero_of_alt_four`: the same when at most four coefficients are nonzero. A combination
  of at most four dyads is never a nonzero alternating matrix.
* `finrank_dyadSpan_ten`: `dim J = 10`.
* `finrank_polarSpan_le_four`: `dim U ≤ 4`, since `10 - 6 = 4`.
* `finrank_polarSpan_le_of_ker`: if `K ⊆ J` is killed by `polarPart`, then
  `dim U + dim K ≤ 10`.
* `polarPart_ne_zero_of_four`: with `dim U = 4` and nonzero factors, no label is square.
* `square_unique_of_three`: with `dim U = 3` and nonzero factors, at most one label is square.
  For two squares `t ≠ t'`, either `dyad_{t'} ∈ Alt + k dyad_t`, which gives an alternating
  combination of two dyads, or the polar kernel has dimension 8.

[Written proof](../../proofs/maximal_flat_polar_obstructions.pdf)
