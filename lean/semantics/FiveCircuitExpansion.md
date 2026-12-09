# Coefficient extraction

[Lean source](../OctonionRank/LowerBound/FiveCircuitExpansion.lean)

`cubic_vector_coeffs_zero`: over an infinite field, if `c₀ + s c₁ + s² c₂ + s³ c₃ = 0` for every scalar `s` then all `cᵢ = 0` (coordinatewise, via `Polynomial.eq_zero_of_infinite_isRoot`). Used to read off the Taylor coefficient identities of `A(x+sw) Adj(x+sw) = ν(x+sw)`.
