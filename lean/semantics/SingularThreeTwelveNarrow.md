# The narrow case of an eleven-label canonical restriction

[SingularThreeTwelveCanonical.lean](../OctonionRank/LowerBound/SingularThreeTwelveCanonical.lean) records explicit products for `W = ⟨e₀,e₁,e₂⟩` (`canonicalSingularThreeSpace`, coordinates `(a,u₀,u₁,u₂,v₀,v₁,v₂,b)`). The second input `e₆` annihilates `W` (`stt_zorn_canonical_mul_e6`), every product with `W` has zero last coordinate (`stt_zorn_canonical_seven`), and `zorn x e₆ = (x₃,-x₅,x₄,0,0,0,x₇,0)`. The vector `x₀ = (a₀,a₁,a₂,1,0,0,0,0)` annihilates every `y` with `y₁=y₂=y₃=y₇=0` and `y₆ = -(a₀y₀+a₁y₄+a₂y₅)` (`stt_zorn_block_radical`). The products of `x₀` with `e₇`, `e₂`, `e₁` read off the coordinates `ζ₃`, `ζ₄`, `ζ₅` of a covector.

[SingularThreeTwelveNarrow.lean](../OctonionRank/LowerBound/SingularThreeTwelveNarrow.lean), `zorn_canonical_eleven_second_extras_rank`: a length-eighteen decomposition with exactly eleven labels active on `W` (set `I`) cannot have the second factors of the other seven labels (set `O`) spanning at most five dimensions.

1. Minimality on `W` gives `b_i(e₆) = 0` and `(c_i)₇ = 0` for `i ∈ I`.
2. `Y = labelKernel d.b O` consists of second inputs with `y₁=y₂=y₃=y₇=0`. The last output coordinate of `zorn x y` expands over the labels and vanishes, and the coordinate inputs `e₄,...,e₇` read off `y₁,y₂,y₃,y₇`. Also `e₆ ∉ Y`, since `zorn e₃ e₆ = e₀` needs an extra label with `b_t(e₆) ≠ 0`. The projection to `(y₀,y₄,y₅)` is injective on `Y`, so `dim Y = 3`, and `y₆` is a linear function of `(y₀,y₄,y₅)` on `Y`. Hence `Y` is totally singular and has the explicit first radical `x₀ ∈ e₃ + W`.
3. `Y` is killed by the seven labels of `O` and has at least eleven active labels, so its support is exactly `I`. Second-mode minimality gives `a_i(x₀) = 0` for all `i ∈ I`.
4. `labelKernel d.c O` has dimension at least one because `|O| = 7`. A nonzero `ζ` in it is killed coordinate by coordinate. Contracting with `e₆` gives `ζ₀=ζ₁=ζ₂=ζ₆=0`, contracting with `x₀` gives `ζ₃=ζ₄=ζ₅=0`, and then `ζ₇ ≠ 0` would force every output factor to have zero last coordinate, against `(zorn e₇ e₇)₇ = 1`.

The argument uses only the rank bound eleven for three-space restrictions. It does not use the thirteen-label four-space exclusion.

[Written proof](../../proofs/singular_three_space_gale_poles.pdf)
