# Constant and linear coefficients of the Schur numerator

`affinePolynomialMatrix` lifts two field matrices to a polynomial matrix with the first as its constant coefficient and the second as its linear coefficient. `affine_schur_numerator_first_coefficients` identifies the degree-zero and degree-one coefficients of `X² C(a) J - Q H P`. The term containing `J` vanishes in both coefficients because it is divisible entrywise by `X²`. The degree-one coefficient is the negative sum of the three products obtained by taking one linear coefficient and the other two constant coefficients.

`affineSchurFirstCoeff` packages that degree-one expression as a linear map of the direction when the three linear coefficients themselves come from linear maps. This is the additivity used when comparing the Schur identities at two directions and their sum.
