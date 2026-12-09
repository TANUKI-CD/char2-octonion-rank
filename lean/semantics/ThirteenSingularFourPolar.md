# Polar forms and Frobenius squares

[ThirteenSingularFourPolar.lean](../OctonionRank/LowerBound/ThirteenSingularFourPolar.lean) collects the algebra of the polar map for the summands of a wedge decomposition. It supports the normal-form argument described in [ThirteenSingularFourCenter](ThirteenSingularFourCenter.md).

`productPolar a b` is the function `(x, y) ↦ a x b y + a y b x`, the polar form of the quadric `a b`. In characteristic two it is the bivector `a ∧ b` viewed as an alternating form. `quadPolar` is polarization `q ↦ (x,y) ↦ q(x+y) - q x - q y` as a linear map on all functions, and `quadPolar_product` identifies it with `productPolar` on products. Squares of linear forms have zero polar form in characteristic two (`quadPolar_square`).

`productPolar_radical` says that for independent `a, b` the radical of their polar form is the common kernel. `productPolar_plucker` is the Plücker relation `P₁₂P₃₄ + P₁₃P₂₄ + P₁₄P₂₃ = 0` for a decomposable form, in characteristic two.

`squares_linearIndependent` is Frobenius independence. Over an algebraically closed field of characteristic two, the squares of independent linear forms are independent functions. The proof takes square roots of the coefficients and uses `(∑ cᵢ sᵢ)² = ∑ cᵢ² sᵢ²`.

`exists_dual_vectors`, `dual_vectors_expansion`, and `functional_expansion` give the dual family of four independent forms. Every vector and every linear form is expanded in it.

For a wedge decomposition `E`, `E.P l` and `E.f l` are the polar form and the quadric of summand `l`. `E.IsSquare l` means that `b l` is a multiple of `a l`. `square_polar_card_le` counts inside the three-dimensional quadric span. Square summands with independent first factors, together with summands with independent polar forms, number at most three. The square quadrics and the nonsquare quadrics are independent, since polarization kills the former and separates the latter. `quadric_eq_zero_of_polar` states that once three polar forms are independent, polarization is injective on the quadric span. Any relation `∑ c l • P l = 0` then gives `∑ c l • f l = 0`.

[Written proof](../../proofs/one_seven_independent.pdf) · [Written proof](../../proofs/totally_singular_four_space_exclusion.pdf)
