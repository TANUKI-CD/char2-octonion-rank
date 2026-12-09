# Dyad span, polar parts, and the four-label rule

Module: [RegularTenFlatSpan.lean](../OctonionRank/LowerBound/RegularTenFlatSpan.lean). Part A
of the regular ten-label flat. The group note is
[RegularTenFlatIndependent.md](RegularTenFlatIndependent.md).

## Definitions

* `RegularSide.dyad s t` is the matrix `(i, j) ↦ x_t i · y_t j`, the projected dyad `x_t yₜᵀ` of
  label `t`. Rows are indexed by the first factor `x`.
* `altSubmodule F` is the subspace of matrices satisfying `IsAltMatrix`.
* `RegularSide.polarPart M = M + Mᵀ`, a linear map. On a dyad it gives `x yᵀ + y xᵀ`. In
  characteristic two this is the bivector `x ∧ y`, the polar form of the split quadric `x·y`.
  A label is called *square* when `polarPart (s.dyad t) = 0`, that is when its quadric is a
  square.

## Theorems

* `functional_A`: `f (A v) = ∑_t α_t(v) f(dyad_t)` for a linear functional `f`.
* `functional_eq_zero_of_four`: a functional killing the alternating matrices and four dyads
  kills all ten. This is `relation_eq_zero` from [RegularTenFlatSide.md](RegularTenFlatSide.md).
* `exists_functional_dyad_ne_zero`: a functional nonzero on an alternating matrix is nonzero on
  some dyad.
* `dyad_mem_of_four` (the four-label rule): let `V` be a subspace with `altSubmodule F ≤ V`,
  and let `V` contain four of the ten dyads. Then it contains all ten. The proof dualizes: every
  functional annihilating `V` kills the alternating matrices and the four dyads.
* `polarPart_alt`: in characteristic two the polar part of an alternating matrix is zero.
* `polar_mem_of_four`: a subspace `V` containing the polar parts of four dyads contains all ten
  polar parts. `V` need not contain anything else. Apply `dyad_mem_of_four` to the preimage
  `V.comap polarPart`, which contains the alternating matrices by `polarPart_alt`.

## Meaning

In characteristic two the map `q(M) = Xᵀ M X` to quadratic forms has kernel exactly the
alternating matrices. So a subspace containing `altSubmodule F` is the preimage of a subspace
of quadrics. `dyad_mem_of_four` then says that the quadrics of any four labels span the same
space as all ten. This is the four-label rule. The Lean statement does not assume that
the quadratic image is four-dimensional. It is the spanning form, which holds for any side.
`polar_mem_of_four` is the same rule for the polar images `U`; the polar classification uses it
to bound by three the number of labels in a subspace that misses one of them.

[Written proof](../../proofs/six_label_independence_and_maximal_flats.pdf)
