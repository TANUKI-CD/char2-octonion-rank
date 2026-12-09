# Polynomial numerators for inverse term weights

`polynomialLinearWeights a b` gives the affine term weight `a i + X*b i` embedded in the polynomial ring. The finite set `S` indexes the weights with nonzero constant coefficient in the application. `polynomialRegularDenominator` is their product. `polynomialRegularInverseNumerator` is the product with the chosen factor removed when the label is in `S` and zero otherwise.

`polynomialExceptionalInverseNumerator` multiplies each regular numerator by `X` and uses `d * C ((b i)⁻¹)` for an exceptional label. `polynomial_weight_and_inverse_numerator_product` verifies the identity with common numerator `X*d` label by label. For exceptional labels the hypotheses assert that the constant coefficient is zero and the slope is nonzero. The regular denominator's constant coefficient is the product of its regular constants.

`polynomial_regular_inverse_numerator_coefficients` assumes the chosen regular constant is nonzero. It gives the coefficients of orders zero through two of its divided product. The proof compares coefficients after multiplying back by the affine weight. This computes the three coefficients using polynomial equality over the field.
