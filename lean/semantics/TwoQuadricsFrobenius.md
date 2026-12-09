# A Frobenius fixed-point count

[TwoQuadricsFrobenius.lean](../OctonionRank/LowerBound/TwoQuadricsFrobenius.lean) proves a purely
linear-algebraic lemma used to close the "coincident scroll" case of the cuspidal-quartic step.
[Written proof](../../proofs/common_factor_quartic_intersection.pdf)

`F` is a field of characteristic two (no algebraic closure needed). `sqVec v` is the coordinatewise
square `v^[2]`; `sqVec_sum` is additivity of Frobenius: `(∑ cᵢ vᵢ)^[2] = ∑ cᵢ² vᵢ^[2]`.

`frobenius_fixed_coeff`: let `M` be invertible (`M.det ≠ 0`), `b₀..b₃` the rows of an invertible
matrix with `M bᵢ = κᵢ (N bᵢ)^[2]`, `κᵢ ≠ 0`, and `r = ∑ cᵢ bᵢ` with `M r = κ (N r)^[2]`, `κ ≠ 0`.
Then each `cᵢ` is `0` or `κᵢ/κ`. Proof: by additivity `M r = M (∑ (κ cᵢ²/κᵢ) bᵢ)`, cancel `M` and
compare coordinates in the basis `b`.

`frobenius_fixed_six`: there are no six vectors `r 0, …, r 5` with `M (r t) = κ t • (N (r t))^[2]`,
`κ t ≠ 0`, such that every four of them (every injective `f : Fin 4 → Fin 6`) form an invertible
matrix. With `b = r 0..r 3`, the coordinates of `r 4` and `r 5` are all nonzero (a zero coordinate
would put four of the vectors in a hyperplane, witnessed by a nonzero left kernel vector of the
corresponding matrix), so by the previous lemma `r 5 = (κ 4/κ 5) • r 4`, and then `r 4, r 5, r 0, r 1`
are dependent. Geometrically: `r ↦ M⁻¹(N r)^[2]` is Frobenius-semilinear, its projective fixed points
with nonzero eigenvalue form (a subset of) a copy of `P³(F₂)`, which contains no six points in general
position.

Hypotheses are exactly as stated; the lemma is stronger than needed (any field of characteristic two).
