# Cuspidal-quartic interface for the common-factor branch

Module: `RegularTenFlatCuspStatement`. It contains a definition and no theorem.

`RegularTenFlatCuspidalNormalForm F` is stated for `[Field F] [CharP F 2] [IsAlgClosed F]`.

**Hypotheses.**
* `h : ZornRegularTenFlatCanonical d T` is a canonical regular ten-label flat of an 18-term
  decomposition of the Zorn tensor.
* Both sides of `P := regularTenFlatPairedData h` satisfy `RegularSide.CommonFactor`.

**Conclusion.** There exist
* four linearly independent covectors `c : Fin 4 → Vec 4 F`,
* a scalar `κ`,
* an injective `τ : Fin 10 → F` with every `τ t ≠ 0`,
* scalars `lam : Fin 10 → F`,

such that for every label `t` and every coordinate `k`:

    dot (c k) (P.r t) = lam t * cuspCurve κ (τ t) k,   where cuspCurve κ τ = (1 + κτ, τ², τ³, τ⁴).

**Meaning of the objects.**
* `P.r t` is the coordinatewise square root of the common quadratic column `P.w t`. The columns
  `P.w t` are the coordinates of label `t` in a basis of the relation-orthogonal space; see
  `RegularTenFlatIncidence.md`.
* The basis is an arbitrary choice. A change of basis changes `r` by an invertible linear map,
  which the free covectors `c` absorb, so the proposition does not depend on the choice.

**Geometric reading.** Projectively, the ten points `[r t] ∈ ℙ³` lie on the image of
`τ ↦ (1 + κτ, τ², τ³, τ⁴)` in suitable coordinates. They sit at ten distinct finite parameters,
and none of them is the cusp, which is the point at `τ = 0`. This is Theorem `thm:quartic` of
`common_factor_quartic_intersection.tex`. It does not require `κ ≠ 0`, and the coordinate normal
forms of the two sides are derived from it separately (Theorem `thm:side` there).

**Status.** This is a definition, not an axiom. It is proved as
`regularTenFlat_cuspidal_normal_form` (`CuspQuarticUnconditional.md`), and its consumer is
`regularTenFlat_no_common_factor_pair_of_cusp`.
