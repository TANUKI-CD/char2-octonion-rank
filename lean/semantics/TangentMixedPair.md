# The two-column test at a null input

[Lean source](../OctonionRank/LowerBound/TangentMixedPair.lean)

All statements hold over `[Field F] [CharP F 2]`.

## Tangent directions

`tangent_directions_of_regular_four` takes a four-dimensional polar-regular subspace `H` and a nonzero `p ∈ H`. It produces `m, y, z ∈ H` with:
- `B(p,m) = 1`;
- `B(p,y) = B(p,z) = 0`;
- `B(y,z) = 1`.

## The test

`field_tangent_mixed_test` additionally assumes `[IsAlgClosed F]`. Its hypotheses:
- `d` is a length-eighteen decomposition of `zornTensor` with `ZornSixWise d`, `ZornNoTenFlat d`, and `ZornNoShort d`;
- `p` is nonzero, null, and active on at most twelve labels;
- `i` and `j` are labels;
- `y` and `z` are tangent directions as above, killed by every label inactive at `p` other than `i` and `j`.

Let `A` have the columns `p̄c_i` and `p̄c_j`, and let `B` have the rows `b_i` and `b_j`. The conclusion:
- `A` is injective;
- `B ∘ L_{p̄}` is surjective;
- `B(At) = 0` for all `t`.

The last conclusion says `b_h·(p̄ c_l) = 0` for `h, l ∈ {i, j}`. By `dot_mixedCoefficient` ([MixedCoefficientRelations.md](MixedCoefficientRelations.md)), the mixed covectors `M_{b_i}(c_i)` and `M_{b_i}(c_j)` vanish at `p`.

## Proof

- By [NoShortSupport.md](NoShortSupport.md), `p` has exactly twelve active labels, and the second and third coefficients on them span `Vec 8 F`.
- So `tangent_active_exact` supplies the fill hypothesis, and `zornLeft_ker_eq_range_conjugate` gives `ker L_p = range L_{p̄}`.
- `zorn_two_correction_cover` and `two_corrections_eq_kernel` ([TwoTangentCorrections.md](TwoTangentCorrections.md)) then apply with `Q = L_{p̄}`, which has rank four.

The injectivity and surjectivity conclusions are what [DualTangentMixedPair.md](DualTangentMixedPair.md) needs to repeat the test at a first-order point.

[Written proof](../../proofs/no_ten_flat_mixed_covectors.pdf)
