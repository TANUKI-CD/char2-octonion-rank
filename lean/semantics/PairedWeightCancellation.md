# Cancellation coefficients in the two-pair branch

`pair_weights_have_a_zero_sum_of_unit_and_weight` is the argument in the first mode. The two columns of pair `i` are `a i` and `b i`, with equal nonzero restriction under `E`. The distinct pair restrictions are nonproportional. The canonical span has dimension two, and the weighted combinations use coefficients `1` and `s i`. A match means `s i * r i = 1`, which is equivalent to membership in the canonical span.

If every `1 + s i` is nonzero, two matched pairs map to independent vectors under `E`. Hence `E` is injective on the canonical span, and a nonzero vector `leading` with `E leading = 0` lies outside it. The contraction identity requires the weighted combinations evaluated on the two other pencils to sum to a scalar `q y z` times `leading`. For a potentially unmatched pair, `hDiagonal` supplies an input with a nonzero product coefficient for that pair and zero `q`. All other combinations are inside the canonical span, so the unmatched one must be inside too. Then a nonzero value of `q` gives a contradiction. The theorem concludes that some `1 + s i` is zero.

`canonical_pair_ratios_equal_one_after_cancellation` is used once the weights equal one. At least four canonical pairs have ratio one and vanish under `E` in characteristic two. Two of these span the canonical two-space, so the entire space vanishes under `E`. Since every common pair restriction is nonzero, all ratios are one. The statement returns both that equality and the inclusion of the canonical space in the kernel of `E`.

[Written proof](../../proofs/reducible_six_circuit.pdf)
