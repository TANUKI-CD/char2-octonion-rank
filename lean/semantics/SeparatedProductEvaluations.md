# Independent products of evaluations

`linear_forms_proportional_of_common_nonzero_root` applies to two nonzero linear forms on a two-dimensional space. Their shared nonzero zero vector spans the kernel of either form, so the two forms differ by a nonzero scalar. `nonproportional_linear_forms_have_separating_evaluation` gives a test vector where the first form is nonzero and the second zero.

`product_evaluations_isolate_label` treats the factor index as the finite type `K` and allows a separate evaluation space `X k` for each factor. Its hypotheses supply a nonzero evaluation and a separating evaluation for each competing label in each factor. It assigns distinct factors to at most `Fintype.card K` competitors, so a single tuple of inputs gives a nonzero target product and zero for every competing product.

`independent_product_evaluations` proves linear independence of the products as functions of the tuple of inputs, by evaluating a relation at a test tuple for each coefficient. The all-zero-or-all-nonzero statement uses this on the support of the coefficients. For five products of three forms, any relation with a zero coefficient is supported on at most four products, so every coefficient vanishes.

[Written proof](../../proofs/reducible_six_circuit.pdf)
