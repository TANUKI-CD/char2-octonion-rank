# Coefficients of the cleared comparison matrix

`polynomialMatrixCoeff A k` takes coefficient `k` separately in every entry. The coefficient lemmas describe the convolution of these matrices under multiplication and give the explicit formulas through degree two. They retain the order of the factors.

`polynomialComparisonNumerator` is the sum of regular inverse numerators times their fixed dyads. The dyads are constant matrices lifted entrywise by `Polynomial.C`. Its first three coefficients are those of the cleared comparison matrix. The theorem names its uncleared coefficients by the three sums with weights `1/a`, `−b/a²`, and `b²/a³`. The output expresses the cleared coefficients as the corresponding convolution with the first three coefficients of the common denominator.

`polynomial_comparison_second_coeff_additive` concerns the uncleared coefficient of degree two as a function of the slopes. Its additivity uses the characteristic-two square identity. The constants, dyads, and regular-label set stay fixed in this equality.
