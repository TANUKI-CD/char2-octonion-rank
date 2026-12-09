# Polar types of a six-circuit annihilator

[Lean source](../OctonionRank/LowerBound/SixCircuitGeometry.lean)

A six-label circuit has span dimension five. Its common first-input kernel has dimension three. Since the six labeled summands vanish on that kernel, the remaining support has at most twelve positions. If the polar form vanishes identically there and some vector has nonzero norm, the tangent-pencil restriction lower bound gives at least thirteen active summands. The polar-zero annihilator must therefore be totally singular.

The other theorem concerns a three-space with a nonzero polar pairing and a nonzero null vector in its polar radical. It chooses two normalized null vectors with mutual pairing one. The radical vector spans the one-dimensional space orthogonal to the two null vectors within the three-space, so the three vectors form a spanning frame of the original space. The exact norm formula $ab$ in frame coordinates gives the union of the two totally singular planes $a=0$ and $b=0$, meeting on the specified radical line. The later restriction argument excluding this reducible case needs further support information.

[Written proof](../../proofs/smooth_six_circuit_two_short_roots.pdf)
