# The three polar-normal coefficient families

The coordinate decomposition of Zorn multiplication has two input covector arrays and an output vector array. `Decomposition.toZornTrilinear` identifies each input covector with its normal for the norm polar form and uses the actual output vectors as third-mode normals. Its law is the expansion of $B(xy,z)$ on every triple of input vectors.

`ZornTrilinearDecomposition.toCoordinate` takes the reverse identification for the first two coefficients and uses nondegeneracy of the polar form to recover equality of output vectors. The finite length and individual label positions are preserved in both directions.

`swapFirstSecond` exchanges the two input families and conjugates all three families. This corresponds to the octonion identities $\overline{xy}=\bar y\,\bar x$ and $B(\bar x,\bar y)=B(x,y)$. `swapSecondThird` exchanges the second and third families and conjugates the first, by the adjoint identity $B(xy,z)=B(\bar xz,y)$. Every coefficient is carried by a fixed linear change in its mode, so label dependence and support statements can be transferred with the corresponding change of inputs. [Lean mode symmetries](../OctonionRank/LowerBound/ModeSymmetry.lean)

[Written proof](../../proofs/reducible_six_circuit.pdf) · [Written proof](../../proofs/singular_six_circuit_supports.pdf)
