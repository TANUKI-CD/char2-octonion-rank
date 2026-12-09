# Smooth six-circuit contradiction with a degree-four root

[Lean source](../OctonionRank/LowerBound/SmoothCircuitReduction.lean)

The theorem takes a hypothetical eighteen-term ordinary decomposition of the Zorn tensor over an algebraically closed field of characteristic two. The three frame vectors have the smooth norm form and are annihilated by the six original labels in $E$. The five-wise hypotheses refer to spans of the original factors in all three modes. The three activity exclusions refer to nonzero null inputs in their actual coordinate modes. Smoothness of six-circuit kernels is required in the two opposing modes because it forces six-wise independence in the support of a null eight-label slice.

The assumption on $t_0$ means that four original local labels vanish at that actual projective null point, so the corresponding full slice uses eight labels. The finite root set includes all parameters at which at least one local label vanishes. Each label occurs twice there. The theorem derives the exact root degrees and the overlap inequalities at every degree-four vertex from the two Gale families. The graph argument and local support contradiction then give `False`.

[Written proof](../../proofs/smooth_six_circuit_two_short_roots.pdf)
