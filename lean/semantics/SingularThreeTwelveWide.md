# The graded pole bound excludes eleven-label totally singular three-spaces

[SingularThreeTwelveWide.lean](../OctonionRank/LowerBound/SingularThreeTwelveWide.lean).

Plane geometry:
- `stt_exists_common_zero`: two forms on `F³` have a common nonzero zero.
- `stt_common_zeros_proportional`: common zeros of two non-proportional forms are proportional.
- `sttNormalize` scales a nonzero vector so that its first nonzero coordinate is 1. It picks one representative per projective point.
- `stt_form_arrangement` takes a family `P` of groups. It produces a finite set `X` of nonzero, pairwise non-proportional points, the normalized pairwise intersections of the group lines. In it, two points share at most one group of `P` and every two groups meet. Lines through `x` are `sttVanishingGroups α P x`, the groups of `P` on which all forms vanish at `x`.

Counting:
- `stt_charge_le_orders`: `⌊m²/4⌋ ≤ C(a+1,2) + C(b+1,2)` whenever `m ≤ a+b+1`. This extends `pole_charge_le_orders` beyond `m ≤ 6`.
- `stt_vanishing_groups_le_seven`: at most seven groups vanish at a nonzero point. They are disjoint and nonempty, and at most seven labels vanish there.

`stt_canonical_eleven_false (hG : ZornGradedPoleBound F)` (char 2, algebraically closed) excludes every decomposition with exactly eleven local labels on `W`:
1. Instantiate `hG` with `ι = canonicalLocal d`, `α = localForm d`, `B = localSecond d`, `C = localOutput d`, using `local_factorization`. The ranks are `b = c = 7`, so `b + c = 11 + 3`.
2. Pole groups `P` are those with `lossB + lossC + 1 = |J|`. Sylvester gives `|J| ≤ lossB + lossC` for the other groups, and the group sizes add up to 11. So `|P| ≥ 11 - aB - aC`, with `aB = Σ lossB ≤ 1` and `aC = Σ lossC ≤ 1` (WideSums). Also `|P| ≤ 11`.
3. Apply the pole bound to the arrangement point set `X`. Then `poleCountAt x = |T x|`. The charges give `Σ_x ⌊|T x|²/4⌋ ≤ L(5-aB) + L(5-aC)` with `2L(d) = d²+d+2`, i.e. at most `32 - 5(aB+aC)`.
4. The arrangement bounds give at least `23 + 5(|P|-9) ≥ 33 - 5(aB+aC)`. This is a contradiction.

`zorn_no_eleven_label_wide_extras_of_graded` moves an arbitrary `W` to the canonical space by `zorn_singular_three_canonical_autotopy` and `autotopyTransport`, as in the Reduction module. It does not use the wide hypotheses. `zorn_singular_three_uses_twelve_of_graded` combines this with the reduction.

The hypothesis `hG` is the graded interface. It is discharged in SingularThreeTwelveGaleSeven and SingularSixCircuitGalePoleProof.

[Written proof](../../proofs/singular_three_space_gale_poles.pdf)
