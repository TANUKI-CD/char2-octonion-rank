# Coordinate identities for the canonical three-space

[SingularThreeTwelveCanonical.lean](../OctonionRank/LowerBound/SingularThreeTwelveCanonical.lean).

This module collects explicit Zorn-product computations used by the narrow and wide cases. All are direct coordinate evaluations of `zorn`.
- `stt_dot_single_right/left`: `dot` with a standard basis vector reads off a coordinate.
- `stt_zorn_apply_seven`: the formula for the seventh output coordinate.
- `stt_zorn_right_e6`: `zorn x e₆ = ![x₃,-x₅,x₄,0,0,0,x₇,0]`.
- `stt_zorn_canonical_mul_e6` and `stt_zorn_canonical_seven`: for `x ∈ W = ⟨e₀,e₁,e₂⟩`, the product with `e₆` vanishes and the seventh output coordinate of `zorn x y` vanishes. These are the second-mode and output-mode radicals of `W` used by (L*).
- `stt_zorn_block_radical` and `stt_zorn_radical_e7/e2/e1` are evaluations on the blocks of the narrow-case argument.
- `stt_zorn_e7_e7` and `stt_zorn_e3_e6` are two nonvanishing entries. They show that `e₇ ∉ ann(c_O)`, and similarly in the narrow case.

[Written proof](../../proofs/singular_three_space_gale_poles.pdf)
