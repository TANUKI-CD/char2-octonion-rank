# No off-diagonal side with a four-dimensional irreducible polar span

`regularTenFlat_no_four_dim_side [CharP F 2] [IsAlgClosed F] : RegularTenFlatNoFourDimSide F`
(module `PairedQuadricExclusion`).

Meaning: for every length-18 decomposition `d` of the Zorn (split octonion) tensor and every
canonical regular ten-label flat `T` (`ZornRegularTenFlatCanonical d T`), neither the plus side nor
the minus side of `regularTenFlatPairedData h` has a four-dimensional polar span on which the
Pfaffian `altPf` is irreducible (not a product `l₁ M * l₂ M` of two linear forms on the span).
This is stage two of `RegularTenFlatExclusion` (`RegularTenFlatStages`), exactly as stated there.

[Written proof](../../proofs/regular_pencil_paired_quadrics.pdf) (types of paired quadrics, smooth
versus common factor, smooth versus cone) · [Written proof](../../proofs/smooth_polar_pair_exclusion.pdf)
(both smooth) · [Written proof](../../proofs/cone_polar_pair_exclusion.pdf) (both cones) ·
[Written proof](../../proofs/cone_with_common_factor_exclusion.pdf) (cone versus common factor)

Proof structure.
1. `PairedQuadricTenFlat.regularTenFlat_no_four_dim_side_of`: the two sides are Hodge-paired in
   both orders (`hodgePaired_of_hodge` with `zornAltMinus_eq_hodge`, `zornAltPlus_eq_hodge`);
   the partner is not of square type by `square_pair_false` (stage one); apply
   `four_dim_pair_false_of`.
2. `PairedQuadricFourDim.four_dim_pair_false_of`: bring the four-dimensional side to smooth or
   cone normal form (`exists_smooth_or_cone`); classify the partner (`polar_classification`):
   square (excluded), common factor (`smooth_cf_pair_false`, `cone_cf_pair_false`), or
   four-dimensional, normalized again; then smooth–smooth (`smooth_smooth_pair_false`),
   smooth–cone (`smooth_cone_pair_false`, both orders by `HodgePaired.symm`), cone–cone
   (`cone_cone_pair_false`, ConePair helper).
3. `PairedQuadricSmoothSmooth.smooth_smooth_pair_false`: reduction to `SmoothPairCore`
   (`smooth_pair_core`) and `SmoothPairCore.false` by normal forms of the twist
   (see `PairedQuadricSmoothPairCore.md`, `PairedQuadricSmoothCore.md`).

`HodgePaired s₁ s₂` (module `PairedQuadricPair`): same first coefficients `α` and
`s₂.A v = c • (Y * hodgeAlt (s₁.A v) * Yᵀ)` with `Y` invertible and `c ≠ 0`. It is symmetric
and invariant under congruence of either side, which is why the normal forms may be chosen
independently on both sides. The case theorems are therefore stronger than needed (they apply to
any Hodge-paired pair, not only the plus/minus pair of a flat).

Helpers' modules used: `DetPreserver` (similitudes of `det` on `2 × 2` matrices),
`PolyMatMult` (root multiplicity of polynomial-matrix determinants), `ConePairMain`
(cone–cone), `SmoothDiagUnitMain` (smooth core, unit diagonal twist), `SmoothJordanMain`
(smooth core, Jordan twist).
