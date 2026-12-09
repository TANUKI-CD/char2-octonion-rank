# Polynomial and coordinate tools for the coincident-scroll reduction

[CoincidentReducePoly.lean](../OctonionRank/LowerBound/CoincidentReducePoly.lean), used by the
`CoincidentReduce*` modules (the reduction of `CuspCore.coincident_false`).

* `coeffs_zero_of_cofinite` (`[Infinite F]`): if `c0 + c1 τ + c2 τ² + c3 τ³ + c4 τ⁴ = 0` for every `τ`
  outside a finite set `S`, all five coefficients vanish. Proof: the polynomial has infinitely many roots
  (`Polynomial.eq_zero_of_infinite_isRoot`). `coeffs_zero` is the case `S = ∅`. This is how an identity
  "for all `τ ∈ F`" (the `Coincident` condition, a polynomial identity of degree ≤ 4 in `τ`) is turned into
  coefficient equations; an algebraically closed field is infinite, so the hypothesis is met.
* `lin_cancel`: if `(β + τα)·f(τ) = 0` for all `τ` with `(α, β) ≠ 0` and `f` of degree ≤ 4, the
  coefficients of `f` vanish (the linear factor vanishes at most at `τ = -β/α`).
* `pair_cross3_det`: `pair (cross3 u v w) z = det(u; v; w; z)` (rows), i.e. `cross3` is the cofactor
  vector of the last row, as stated in `CuspQuarticCross`.
* `cross3_coords_zero`: if `M` is invertible and `cross3 (u M) (v M) (w M) = 0` (row vectors times
  `M`) then `cross3 u v w = 0`. Proof: pairing with `z M` gives `det(u; v; w; z) · det M = 0` for every
  `z` (`of_vecMul`, `det_mul`). With `M` the matrix of rows `xA, xB, x3, y3`, this transfers the
  `Coincident` condition (stated with the covectors themselves) to their coordinate vectors.
* `exists_coords`, `det_of_indep`, `vecMul_four`, `dot_lin4`: every covector is `g ᵥ* M =
  g₀ xA + g₁ xB + g₂ x3 + g₃ y3` when the four rows are independent (`indepM`).

No hypothesis beyond those displayed; nothing is weaker or stronger than the obvious statements.
