# Local factorization on the canonical totally singular three-space

[SingularThreeTwelveGaleSetup.lean](../OctonionRank/LowerBound/SingularThreeTwelveGaleSetup.lean).

The module fixes a decomposition `d` of the Zorn tensor of any length `r`. It works with the canonical totally singular three-space `W = ⟨e₀,e₁,e₂⟩`, the range of `canonicalSingularThree : Matrix (Fin 8) (Fin 3) F`.

- `canonicalLocal d` (an abbrev) is `subspaceSupport d.a W`. It is the set of first-family labels whose first coefficient vector is not orthogonal (under `dot`) to `W`. These are the local labels. In the eleven-label case it has card 11.
- `localForm d i` is the linear form `v ↦ dot (d.a i) (canonicalSingularThree.mulVec v)` on `F³`. It is the restricted first form `α_i`. `localForm_ne_zero` records that it is nonzero for every local label.
- `localSecond d : Vec 8 F →ₗ (canonicalLocal d → F)` sends `y` to `(dot (d.b i) y)_i`. This is the matrix `B` of the Gale setup.
- `localOutput d : (canonicalLocal d → F) →ₗ Vec 8 F` sends `u` to `Σ u_i • d.c i`. This is the matrix `C`.
- `local_factorization`: `zornLeft (W v) = localOutput ∘ diag(α(v)) ∘ localSecond` for all `v`. The inactive labels drop out because their first form vanishes on `W`. This is exactly the factorization hypothesis of `ZornGradedPoleBound` with `ι = canonicalLocal d`.
- `localSecond_ker` identifies the kernel with `labelKernel d.b (canonicalLocal d)`. `finrank_range_localSecond` and `finrank_range_localOutput` identify the ranks `b` and `c` with the label-span ranks of the local second and output factors.
- `canonical_right_annihilator`: if `zorn x y = 0` for all `x ∈ W`, then `y` is a multiple of `e₆`. `canonical_output_annihilator`: if `dot (zorn x y) ζ = 0` for all `x ∈ W` and all `y`, then `ζ` is a multiple of the seventh coordinate covector. These are direct coordinate computations. They identify the second-mode and output-mode radicals of `W`.

[Written proof](../../proofs/singular_three_space_gale_poles.pdf)
