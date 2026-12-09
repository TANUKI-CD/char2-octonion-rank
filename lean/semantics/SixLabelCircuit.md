# Six active labels force two opposing circuits

[SixLabelCircuit.lean](../OctonionRank/LowerBound/SixLabelCircuit.lean) defines the required six-label circuit by its position count, total span dimension five, and dimension five after erasing each individual position. The last condition asserts independence of every five-element subfamily. All the statements concern actual labels of a decomposition.

Under the hypothesis that every five coefficients in each opposing mode are independent, a six-active null input has opposing ranks at least five. Its slice rank is four, so Sylvester bounds the sum by ten and both ranks equal five. Taking the same six-position set in each opposing mode gives a circuit. The two opposing common annihilators are totally singular. The second annihilator is already contained in the right kernel of the null slice. For the output annihilator, the coordinate-to-polar isomorphism and polar adjoint identity identify it with vectors in the kernel of multiplication by the conjugate of the fixed input. The isomorphism preserves the norm. This implication applies without an algebraic closedness assumption and without requiring the full length to equal eighteen.

[Written proof](../../proofs/reducible_six_circuit.pdf) · [Written proof](../../proofs/singular_six_circuit_supports.pdf) · [Written proof](../../proofs/smooth_six_circuit_two_short_roots.pdf)
