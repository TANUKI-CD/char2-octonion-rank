# Tangent lifts of a decomposition at a null anchor

[Lean source](../OctonionRank/LowerBound/ZornTangentLifts.lean)

All statements hold over a commutative ring `R`; the two recovery theorems also assume `[CharP R 2]`. The ring is a field or the dual numbers over a field in the applications.

## Matrix form of the active labels

Fix a decomposition `d` of `zornTensor` of length `r`, an anchor input `p`, a set `I` of labels, and units `w_i` with `w_i = a_i·p` for `i ∈ I`.

- `tangentLabelInput d p I` is `v ↦ ((a_i·p)(b_i·v))_{i∈I}`.
- `tangentLabelOutput d I` is `u ↦ Σ_{i∈I} u_i c_i`.
- `tangentLabelLift d I w x` is the diagonal map with entries `(a_i·x) w_i⁻¹`. Two such lifts commute (`tangentLabelLift_commute`).

`zorn_sum_dyads` is the operator form `xy = Σ_t (a_t·x)(b_t·y) c_t` of the decomposition. From it:
- **`tangentLabel_anchor`.** If every label outside `I` vanishes at `p`, then `C(Bv) = pv`.
- **`tangentLabel_factor`.** `C(X_x(Bv)) = Σ_{j∈I} (a_j·x)(b_j·v) c_j`.
- **`tangentLabel_error`.** `xv − C(X_x(Bv)) = Σ_{j∉I} (a_j·x)(b_j·v) c_j`. The error of a lift is the contribution of the labels inactive at the anchor.

This is the normalization `D_{E₁₁} = 1` of the quaternion proof, taken at an arbitrary anchor and without restricting the first input.

## Recovery of the null kernel

`zorn_tangent_lift_recover` takes the following data:
- `ker L_{p̄} ⊆ range L_p`;
- tangent directions `y`, `z` with `B(p,y) = B(p,z) = 0` and `B(y,z) = 1`;
- maps `B`, `C`, `X`, `Y` with `X`, `Y` commuting, `CB = L_p`, and `L_y − CXB`, `L_z − CYB` taking values in a submodule `G`.

Let `v ∈ ker L_p` with `CXBv = yv` and `CYBv = zv`. Then `v ∈ L_{p̄}(CX(ker C) + CY(ker C) + G)`.

The proof uses:
- the polarized composition identity `x̄(yz) + ȳ(xz) = B(x,y) z` (`zorn_polarized_composition`) with `B(y,z) = 1`;
- the tangency `B(p,y) = B(p,z) = 0`;
- `commuting_lift_difference_mem` ([TangentCommutingLifts.md](TangentCommutingLifts.md)).

`zorn_tangent_kernel_le_corrections` adds the hypothesis `ker C ⊆ B(ker L_p)` and concludes `v ∈ L_{p̄}(G)`. For `k = Bv'` with `pv' = 0`, the terms coming from `CX(ker C)` and `CY(ker C)` are killed by `L_{p̄}`, again by polarized composition and tangency.

[Written proof](../../proofs/no_ten_flat_mixed_covectors.pdf)
