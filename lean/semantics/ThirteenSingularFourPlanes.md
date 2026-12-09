# Complementary factor planes

[ThirteenSingularFourPlanes.lean](../OctonionRank/LowerBound/ThirteenSingularFourPlanes.lean) excludes two summands of a nine-term wedge decomposition whose factor planes `span(a i, b i)` and `span(a j, b j)` are complementary. This is the core of the polar classification in the rank-nine normal form of [one_seven_independent.tex](../../proofs/one_seven_independent.pdf), the Pfaffian cases with mixed block of rank one or two.

The hypotheses use the dual vectors `v 0, …, v 3` of the four independent factors `a i, b i, a j, b j`. The mixed block of a polar form is its values on `(v m, v n)` with `m ∈ {0,1}` and `n ∈ {2,3}`. The planes of `i` and `j` have zero mixed blocks.

`complementary_mixed_zero` treats the case where every summand has zero mixed block. It also assumes that the square summands vanish at one nonzero vector `x` of the first block. By the Plücker relation each nonsquare summand has its two factors vanishing on the first or on the second block. The pair `(x, v 2)` then annihilates every dyad, which `not_all_dyads_vanish` forbids.

`complementary_mixed_ne_zero` treats mixed blocks that are all multiples `u_l B` of one nonzero block `B`, with no square summand. The linear functional `Λ(M) = B₂₄M(v₀,v₂) + B₂₃M(v₀,v₃) + B₁₄M(v₂,v₁) + B₁₃M(v₃,v₁)` vanishes on every dyad by `mixed_certificate`. Evaluating it on the four alternating forms built from the factors recovers each entry of `B`, so `B = 0`.

`mixed_certificate` is a polynomial identity in characteristic two. The six products `T · m`, with `T` the value of `Λ` on a dyad and `m` its six `2 × 2` minors, lie in the ideal of the four mixed-block equations. The cofactors are checked by `linear_combination` with the characteristic-two relation. Some minor is nonzero because the factors are independent (`exists_minor_ne_zero`). This single identity covers both mixed ranks one and two.
