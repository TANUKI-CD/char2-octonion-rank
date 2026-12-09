# Stages of the regular ten-label flat exclusion

Module: `RegularTenFlatStages`. `zorn_no_regular_ten_flat_of_stages` proves
`ZornNoRegularTenFlat F` for `[Field F] [CharP F 2] [IsAlgClosed F]` from three propositions about
canonical regular flats (`ZornRegularTenFlatCanonical d T`, see `RegularTenFlatFrame.md`). They are
stated for the two sides `(regularTenFlatPairedData h).plusSide` and `.minusSide` (see
`RegularTenFlatBlocks.md`).
* `RegularTenFlatNoSquareSide F`: neither side has all labels square (polar image zero).
* `RegularTenFlatNoFourDimSide F`: neither side has a four-dimensional polar span with irreducible
  Pfaffian. Over an algebraically closed field this covers the smooth and cone types of
  `regular_pencil_paired_quadrics.tex`.
* `RegularTenFlatNoCommonFactorPair F`: the two sides are not both of common-factor type
  `RegularSide.CommonFactor`. This is the final branch, treated in
  `common_factor_diagonal_obstruction.tex`, `common_factor_quartic_intersection.tex`, and
  `six_label_dependence.tex`.
The assembly uses the canonical reduction, the nonvanishing of factors, independence of the dyads
on both sides, and the polar classification of each side. Each proposition quantifies over the full
canonical decomposition, so every fact about the eighteen-term decomposition remains available to
its proof. The three propositions are hypotheses of this module, not axioms. All three are proved:
`regularTenFlat_no_square_side` (`RegularTenFlatNoSquare.md`), `regularTenFlat_no_four_dim_side`
(`PairedQuadricExclusion.md`), and the common-factor pair through
`regularTenFlat_no_common_factor_pair_of_cusp` with `regularTenFlat_cusp_side_forms` and
`regularTenFlat_cuspidal_normal_form` (`RegularTenFlatCuspTerminal.md`, `CuspSideMain.md`,
`CuspQuarticUnconditional.md`). `zorn_no_regular_ten_flat` in `Results/ExactRank.lean` assembles them.

The flat itself comes from `zorn_ten_flat_annihilator_regular` in
[SixWiseFlatExclusion.lean](../OctonionRank/LowerBound/SixWiseFlatExclusion.lean). Under six-wise
independence alone, ten first coefficients of rank six have a two-dimensional annihilator,
supported on the other eight labels. It is not totally singular, since
`zorn_null_pencil_support_ge_nine` (in `EightLabelPencils`) would require nine labels, and its
null-activity premises follow from six-wise independence. It is not tangent, since a tangent pair
needs twelve labels. By the trichotomy of planes for the polar form it is polar-regular. A flat in
the second or third family is moved to the first position by the cycles `zornCycle (zornCycle d)`
and `zornCycle d`, which preserve six-wise independence.

[Written proof](../../proofs/common_factor_diagonal_obstruction.pdf) · [Written proof](../../proofs/maximal_flat_polar_obstructions.pdf) · [Written proof](../../proofs/regular_pencil_paired_quadrics.pdf) · [Written proof](../../proofs/six_label_independence_and_maximal_flats.pdf)
