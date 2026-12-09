# Secants of the smooth ternary conic

[Lean source](../OctonionRank/LowerBound/SmoothConicSecants.lean)

The set `E` consists of six distinct original decomposition labels whose first factors vanish on all three frame vectors. A local label has its original index in the complement of `E`. Every local form is nonzero at the radical vector. The proof uses the tangent restriction at a null point orthogonal to the radical. If one more label vanished at the radical, there would be a nonzero null point of the frame where that same label vanished. The tangent two-space would then have seven erased labels, contradicting its intrinsic rank bound of twelve.

In the frame coordinates a local linear form has coefficients $(a,b,c)$ with $c\ne0$. Its restriction is $a t^2 + c t + b$ in the finite chart and has value $a$ at infinity. If $a=0$, the finite polynomial has one root plus the root at infinity. If $a\ne0$, its two finite roots exist over the algebraically closed field and differ because $c\ne0$. The set recorded by `zorn_conic_local_roots_finite` is the union of the actual root sets, with each original local label occurring at exactly two of its vertices and with at least one occurrence at every vertex.

[Written proof](../../proofs/smooth_six_circuit_two_short_roots.pdf)
