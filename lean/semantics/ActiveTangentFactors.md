# Active factor maps at a twelve-label null input

[Lean source](../OctonionRank/LowerBound/ActiveTangentFactors.lean)

All statements hold over a field `F`, for the maps of [ZornTangentLifts.md](ZornTangentLifts.md).

- **`tangentLabelOutput_range`.** The range of the active output map is `labelSpan d.c I`.
- **`tangentLabelInput_ker`.** If every label of `I` is active at `p`, the kernel of the active input map is `labelKernel d.b I`.
- **`null_left_kernel_finrank`.** For a nonzero null `p`, `ker L_p` has dimension four. This is the rank-four statement `zornLeft_four_at_null`.
- **`tangent_active_exact`.** Let `p` be nonzero and null with exactly twelve active labels `I`, and suppose the second and third coefficients on `I` both span `Vec 8 F`. Then `ker C = B(ker L_p)`.
  - The input map `B` is injective.
  - `C` is surjective, so `dim ker C = 12 − 8 = 4`.
  - `B(ker L_p) ⊆ ker C` by `tangentLabel_anchor`, and it has dimension four.

  This is the "fill" hypothesis of the recovery theorems: the hidden kernel of the active labels is exactly the lift of the null kernel.

[Written proof](../../proofs/no_ten_flat_mixed_covectors.pdf)
