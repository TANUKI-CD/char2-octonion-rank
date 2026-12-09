# The graded pole bound with seven output dimensions

[SingularThreeTwelveGaleSeven.lean](../OctonionRank/LowerBound/SingularThreeTwelveGaleSeven.lean).

SingularSixCircuit proved `zorn_graded_pole_bound_eight` (`b = 7`, `c = 8`, twelve labels). This module proves the case `c = 7` (eleven labels), following the same proof. The differences are:
- `gale_output_seven_zero`: if `finrank (range C) = 7`, then `C v 7 = 0` for all `v`. The kernel of `outputEvaluation C` has dimension one (`rank Cᵀ = rank C = 7`). By the factorization, its nonzero elements annihilate every product `zorn x y` with `x ∈ W`. So it is spanned by the seventh coordinate covector (`canonical_output_annihilator`).
- The output matrix is cut to its first seven rows: `galeCmSeven C`, rows `outCoordSeven = 0..6`. It has the same kernel as the eight-row `galeCm C` (`galeCmSeven_ker`). Its transpose has the same range as `outputEvaluation C` (`outputEvaluation_range_seven`). So the Gale losses are unchanged, and `Cm` has full row rank 7.
- The second-side graded slice kernel is unchanged: the eighth row of the coefficientwise map is zero. The slice kernel dimension 3 and the residue inclusion are reused through the kernel equality.
- `gale_output_graded_kernel_dimension_seven`: the output-side graded kernel is SingularSixCircuit's `transposeGradedKernel` without its free seventh coordinate. The two are related by an explicit linear equivalence `ker × H ≃ transposeGradedKernel`. This gives `finrank + 5(n+1) + 4 = 3·C(n+3,2)`.
- `gale_degree_assembly` is applied with parameters `bg = bf = 5`, `eη = eτ = 3`, and `|ι| = 11`.

`stt_zorn_graded_pole_bound_seven` is the conclusion of `ZornGradedPoleBound` under `finrank C.range = 7`. `stt_zorn_graded_pole_bound [Infinite F] : ZornGradedPoleBound F` covers the full interface: `7 ≤ c ≤ 8` splits into this case and `zorn_graded_pole_bound_eight`.

[Written proof](../../proofs/singular_three_space_gale_poles.pdf)
