# The cleared inverse sandwich

`cleared_gale_inverse_sandwich` takes two polynomial matrices with both products equal to `X ^ 2 * C a * d` times the identity. The hypothesis `d.coeff 0 ≠ 0` permits cancellation at the end. `R` and `T` are the constant and linear coefficients of the Schur numerator `M`.

`K₀,K₁,K₂` are the comparison coefficients before multiplying by the denominator `d`. The three hypotheses about `G` record exactly the convolution with the coefficients of `d`. The two constant product equations and the linear product equation imply `R*K₀ = 0` and `R*K₁*R = 0`. This makes the terms from the higher coefficients of `d` vanish in the degree-two sandwich.

The degree-two product equality gives `R*K₂*R - T*K₀*T = a • R`. The products have the same order as the underlying block maps. This statement applies over any field. Characteristic two is used later for additivity of the degree-two comparison coefficient.

[Written proof](../../proofs/reducible_six_circuit.pdf)
