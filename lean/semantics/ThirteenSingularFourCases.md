# Three independent polar forms and meeting planes

[ThirteenSingularFourCases.lean](../OctonionRank/LowerBound/ThirteenSingularFourCases.lean) proves the dimension statements of the rank-nine normal form in [one_seven_independent.tex](../../proofs/one_seven_independent.pdf). The proofs are elementary linear algebra and differ from the written polar classification.

`exists_three_polars` shows that three summand polar forms of a nine-term wedge decomposition are linearly independent. This is the written claim `dim U = 3`. The cases with at most two independent polar forms each produce a pair of independent vectors annihilating every dyad. The count `square_polar_card_le` bounds the span of the square summands' factors: at most three dimensions, two, or one in the respective cases. `false_of_all_square` uses a common kernel of all factors. `false_of_polar_rank_one` uses the common kernel of one factor plane together with the common kernel of the square factors. `false_of_polar_rank_two` treats complementary planes by [`complementary_mixed_zero`](ThirteenSingularFourPlanes.md) and meeting planes by a common kernel vector of both planes.

`not_isSquare` states that no summand has proportional factors. Otherwise one square and three independent polar forms would give four independent quadrics in a three-dimensional span.

`planes_meet` states that the four factors of any two summands are linearly dependent, so any two factor planes meet. Complementary planes give a third summand whose polar form is outside their span. All polar forms lie in the span of these three, so all mixed blocks are multiples of one block, and the two complementary-plane lemmas exclude both possibilities.

The general helpers `exists_common_kernel`, `exists_independent_subfamily`, and `common_kernel_of_dependent` are standard finite-dimensional facts.
