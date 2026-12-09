# Minimum eleven-label totally singular three-spaces

[SingularThreeTwelveRadicals.lean](../OctonionRank/LowerBound/SingularThreeTwelveRadicals.lean) specializes the minimality lemmas to the Zorn tensor. Throughout, `d` is a decomposition of `zornTensor` of any length, and supports are `subspaceSupport`, counting label positions.

`zorn_eleven_label_second_radical`: let `W` be a totally singular first-input space of dimension three with exactly eleven active labels. If `zorn x y0 = 0` for all `x ∈ W`, every active label has `dot (d.b i) y0 = 0`. Otherwise the restriction would have rank at most ten, against `zorn_singular_three_restriction_lower` (rank at least eleven).

`zorn_eleven_label_output_radical`: same hypotheses on `W`. If `dot z0 (zorn x y) = 0` for all `x ∈ W` and all `y`, every active output factor satisfies `dot z0 (d.c i) = 0`.

The second-mode statements use `swapFirstSecond`. The new first coefficients satisfy `dot (e.a i) (conj y) = dot (d.b i) y` and the new second coefficients satisfy `dot (e.b i) (conj x) = dot (d.a i) x` (`stt_swapFirstSecond_dot_a`, `stt_swapFirstSecond_dot_b`). Hence the support of the conjugate image of a second-input space `Y` in the new first mode equals `subspaceSupport d.b Y`. Conjugation preserves the norm and the dimension.

`stt_zorn_singular_three_second_support_lower`: a totally singular three-dimensional space of second inputs has at least eleven active labels in the second family.

`zorn_eleven_label_second_space_first_radical`: if such a space `Y` has exactly eleven second-family labels and `zorn x0 y = 0` for all `y ∈ Y`, every label active on `Y` has `dot (d.a i) x0 = 0`. The radical `x0` becomes the second radical `conj x0` of `conj Y` because `conj (zorn x0 y) = zorn (conj y) (conj x0)`.

[Written proof](../../proofs/singular_three_space_gale_poles.pdf)
