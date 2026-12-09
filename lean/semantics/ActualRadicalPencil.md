# Applying the cleared Schur identities to a Zorn pencil

`zorn_local_slice_frames` starts with a regular first input supported on twelve labels. Its Zorn slice is invertible, so the local factorization forces the fixed input coefficient map to be injective and the fixed output coefficient map to be surjective. The twelve-dimensional frame theorem then provides both completions and their inverses. `zorn_completed_pencil_upper_left` identifies the upper-left block of their polynomial product with the actual octonion multiplication slice, using the given matching eight rows and columns.

`zorn_completed_radical_pencil` fixes those frames and considers the pencil at `x` in direction `w`. The vector `x` is nonzero and null, the direction is regular, and their polar pairing vanishes. The labels outside `L` vanish on both. The active set `S` consists precisely of labels with nonzero evaluation at `x`. `hSlope` asserts nonvanishing of the slopes on its complement, and `hPair` asserts weighted residue cancellation on the same complement in the intrinsic Gale spaces. The coordinate lemma transports that pairing to the lower-right block.

The outputs give the normalized degree-two sandwich with `R` and `T` the first two coefficients of the Schur numerator, and `K₀,K₂` the uncleared comparison coefficients. The determinant orders count the exceptional labels through `k`. The constant rank relation uses `K₀` because `G(0)` is a nonzero scalar multiple of it. All coefficients and determinant orders are taken at the polynomial parameter zero.

[Written proof](../../proofs/reducible_six_circuit.pdf)
