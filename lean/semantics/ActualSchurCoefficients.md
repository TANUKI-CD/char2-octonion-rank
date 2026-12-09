# First Schur coefficients in fixed Zorn frames

`zorn_completed_radical_schur_coefficients` fixes the two frames, the label set, and the base point `x`. For every direction `w`, the completed pencil is affine, with its constant coefficient given by completing the slice at `x` and its linear coefficient given by applying the same completed term map to the evaluations at `w`. The conjugate left-multiplication block is affine for the same reason.

The theorem returns the explicit constant numerator `R = -(Q₀ H₀ P₀)` and a single linear map `T` of the direction giving its degree-one coefficient. The symbols `P₀,Q₀` here denote the upper-right and lower-left blocks of the completed evaluation at `x`, and `H₀` is the matrix of left multiplication by the conjugate of `x`. The `R` in the statement is independent of the chosen direction.

[Written proof](../../proofs/reducible_six_circuit.pdf)
