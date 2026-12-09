# Polar types of pencils, eight-label spans, and ten-active inputs

[SixWiseFlatSmallFlats.lean](../OctonionRank/LowerBound/SixWiseFlatSmallFlats.lean) proves the polar trichotomy for pencils, the rank bound for eight labels, and the opposing short inputs at a ten-active null input. [Written proof](../../proofs/six_label_independence_and_maximal_flats.pdf)

`zorn_tangent_support_lower`: if a subspace contains an anisotropic `u` and a nonzero null `p` with `B(u,p)=0`, it supports at least twelve labels. This is the existing tangent-pair restriction bound twelve composed with the restriction-support inequality.

`zorn_two_space_trichotomy` (characteristic two, algebraically closed): a two-dimensional subspace is totally singular, or contains such a tangent pair, or is `ZornPolarRegular`. If the polar form is nonzero on the pencil it is a nondegenerate alternating form there, giving polar regularity. If it vanishes and the pencil is not totally singular, a square root of `-N(w)/N(u)` produces the null partner of an anisotropic `u`.

`zorn_eight_first_rank_ge_seven` (and second, third modes): every eight coefficient vectors span at least seven dimensions. The annihilator `P` of a rank-six eight-label set is a pencil supported on the other ten labels. It is not totally singular (no sparse singular pencils) and not tangent (twelve labels needed), so it is polar-regular, contains an anisotropic vector, and contains a hyperbolic pair of null vectors. These have activity four or ten, and are not both four-active by uniqueness. So one null vector of `P` is active on all ten labels outside the set; Sylvester and `ZornNoTenFlat` give second rank at most seven there, hence a nonzero second input `y` killed by those ten second coefficients. Every element of `P` kills the other eight first coefficients, so `P y = 0`, and the anisotropic element forces `y = 0`.

`card_le_seven_of_rank_le_six`: a label set of rank at most six in such a family has at most seven labels.

`zorn_ten_active_first_opposing_shorts`: at a ten-active null first input both opposing ranks on the active labels are seven (Sylvester and `ZornNoTenFlat`), and their annihilator lines are four-active second and third inputs whose supports avoid the active labels (they use at most the eight inactive labels and are null).
