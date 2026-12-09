# The actual radical pencil on 8 + h local labels

[FourCircuitRadicalPencil.lean](../OctonionRank/LowerBound/FourCircuitRadicalPencil.lean) instantiates the abstract statements of `FourCircuitCompletion` for an actual length-eighteen decomposition `d` of the Zorn tensor and a set `L` of local labels with `L.card = 8 + h`. The proofs repeat those of `ActualRadicalPencil`, `ActualSchurCoefficients`, and `RadicalOpposingRankBounds` with `Fin 4` replaced by `Fin h`.

`four_circuit_local_slice_frames` assumes a nonnull first input `w` at which every label outside `L` vanishes. Then the second-coefficient map `y ↦ (b_i·y)_{i∈L}` is injective and the output synthesis `t ↦ Σ t_i c_i` is surjective. The left multiplication by `w` is invertible and factors through the diagonal on `L`. The completed frames `O, O', I, I'` have the actual output and input coefficient matrices in their first eight rows and columns.

`zorn_completed_pencil_upper_left'` identifies the upper-left block of the completed polynomial pencil with the coordinate matrix of left multiplication by `x + X w`. It requires that every label outside `L` vanishes at `x` and `w`.

`four_circuit_completed_radical_pencil` has the following hypotheses. The input `x` is nonzero and null, the direction `w` is nonnull, and `zornPolar x w = 0`. Every label outside `L` vanishes at `x` and `w`. Every local label inactive at `x` has nonzero value at `w` (`hSlope`). The residue sum over inactive labels, `Σ (a_i·w)⁻¹ f_i g(e_i)`, vanishes for every `g` in the annihilator of the input image and every `f` in the kernel of the output map (`hPair`). The conclusions are the cleared second-order identity `R K₂ R − T K₀ T = N(w) R` and the rank relation `rank K₀ + 8 = rank R + k + h`. Here `R, T` are the constant and linear coefficients of the Schur numerator, `K₀ = Σ_{active} a_i⁻¹ U_i` and `K₂ = Σ_{active} (b_i²/a_i³) U_i` are built from the Gale rows `U_i`, and `k` counts the local labels inactive at `x`. Repeated or proportional labels are separate positions of `L`.

`four_circuit_completed_radical_schur_coefficients` shows that the constant coefficient `R = −(P₀₂₁ L_{x̄} P₀₁₂)` of the Schur numerator does not depend on the direction `w`. It also gives the linear coefficient as a linear map `T` of `w`.

`four_circuit_radical_opposing_rank_bounds` proves `rank R + dB ≤ 4` and `rank R + dC ≤ 4`. Here `dB` and `dC` are the dimensions of the annihilators of the second and output coefficients of the actual active labels `activeLabels d x`, at a nonzero null `x` local to `L`.

[Written proof](../../proofs/null_radical_schur_obstruction.pdf)
