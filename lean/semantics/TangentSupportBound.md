# A tangent three-space on thirteen labels

[Lean source](../OctonionRank/LowerBound/TangentSupportBound.lean)

`tangent_support_bound_with_one_kernel` holds over `[Field F] [CharP F 2]`, for a length-eighteen decomposition `d` of `zornTensor`. It derives `False` from the following data:
- a set `R` of five labels;
- a nonzero null `x` and two vectors `y`, `z`, all three annihilated by the first coefficients on `R`, with `B(x,y) = B(x,z) = 0` and `B(y,z) = 1`;
- the second coefficients on the labels `I` active at `x` span seven dimensions;
- the third coefficients on `I` span `Vec 8 F`;
- a label `t` outside `R ∪ I` whose output vector satisfies `x̄ c_t = 0`.

Thus `span{x, y, z}` is a tangent three-space inside the annihilator of `R`. The labels other than `R` number thirteen, split into `I` and `J = Iᶜ \ R`.

## Proof

The proof is the dimension count of [TangentCommutingLifts.md](TangentCommutingLifts.md):
- **Hidden kernel.** `B` and `C` are the active maps at `x`. `B` has a one-dimensional kernel and `C` is surjective, so `dim ker C = |I| − 8`. Also `dim B(ker L_x) = 3`.
- **Error space.** The errors of the two lifts at `y` and `z` lie in `G = span{c_j : j ∈ J}`. Since `x̄c_t = 0`, the image `E = L_{x̄}(G)` has dimension at most `|J| − 1`.
- **Test space.** `W = ker L_x ∩ ker(b_j : j ∈ J)` has dimension at least `4 − |J|`.
- By `zorn_tangent_lift_recover`, `W` maps into `L_{x̄}(CX(ker C) + CY(ker C))` modulo `E`. Counting dimensions in `Vec 8 F / E` gives `4 − |J| − (|J| − 1) ≤ 2(|I| − 8 − 3)`.
- That inequality says `|I| + |J| ≥ 14`, contradicting `|I| + |J| = 13`.

The theorem is the terminal step of [FourActiveExclusion.md](FourActiveExclusion.md).

[Written proof](../../proofs/no_ten_flat_mixed_covectors.pdf)
