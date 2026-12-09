# Full Zorn slices in the canonical smooth spin frame

[Lean source](../OctonionRank/LowerBound/StandardSpinSlices.lean)

The explicit coordinate permutation writes a standard octonion slice as a two-by-two block matrix on four-dimensional copy spaces. The two diagonal blocks are scalar. The bottom left block is the operator recorded in `standardSpinCopyOperator`. The top right block is that operator plus the scalar $(x_1+x_4)I$. This proves directly that the sum of the off-diagonal spin blocks is scalar on the full slice space.

The copy form pairs coordinates zero and one and coordinates two and three. Composing the copy operator with that pairing gives an alternating form. Its contraction is $x_1+x_4$. The square of the copy operator is its contraction times itself plus a scalar operator. In particular a primitive copy operator has scalar square, and a non-scalar square-zero copy operator has zero contraction.

Every smooth frame of the stated kind is carried by an isometric first-mode autotopy from the standard frame. Inside the orthogonal complement of the two chosen null vectors, a null vector paired to the radical vector is constructed by a quadratic equation. Subtracting it from the radical vector gives the other null vector of a hyperbolic pair. The quad-frame autotopy sends their standard sum to the original radical vector, while sending the two standard idempotents to the two original frame vectors.

[Written proof](../../proofs/smooth_six_circuit_two_short_roots.pdf)
