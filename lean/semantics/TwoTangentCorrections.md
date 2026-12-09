# Two correction labels

[Lean source](../OctonionRank/LowerBound/TwoTangentCorrections.lean)

`tangentPairRows b₁ b₂` is the map `v ↦ (b₁·v, b₂·v)`. `tangentPairColumns c₁ c₂` is `(s,t) ↦ s c₁ + t c₂`. Its range is `span{c₁, c₂}` (`tangentPairColumns_range`).

## Statements

- **`zorn_two_correction_cover`** holds over a commutative ring of characteristic two. The hypotheses:
  - `I` is the set of labels active at the anchor `p`, with `w_k = a_k·p`;
  - the tangent directions `y`, `z` satisfy `B(p,y) = B(p,z) = 0` and `B(y,z) = 1`;
  - `y` and `z` are killed by every label outside `I` except two labels `i` and `j`;
  - `ker L_{p̄} ⊆ range L_p`;
  - the active output kernel is filled by `B(ker L_p)`.

  Then every `v` with `pv = 0` and `b_i·v = b_j·v = 0` lies in `span{p̄c_i, p̄c_j}`. The errors of the two lifts are supported on `i` and `j` (`tangentLabel_error`), and at such `v` they vanish. So `zorn_tangent_kernel_le_corrections` applies with `G = span{c_i, c_j}`.
- **`two_corrections_eq_kernel`** holds over a field. Take `A : F² → F⁸`, `B : F⁸ → F²`, and `Q` with `dim range Q = 4`. Suppose every `v ∈ range Q` with `Bv = 0` lies in `range A`. Then:
  - `A` is injective;
  - `B ∘ Q` is surjective;
  - `B ∘ A = 0`.

  Two rows cut the four-space `range Q` down to dimension at least two, and that kernel lies in the at most two-dimensional `range A`. So both are two-dimensional and equal.

In the application ([TangentMixedPair.md](TangentMixedPair.md)), `Q = L_{p̄}`, `A` has the columns `p̄c_i` and `p̄c_j`, and `B` has the rows `b_i` and `b_j`. The conclusion `BA = 0` says `b_h·(p̄c_l) = 0` for `h, l ∈ {i, j}`.

[Written proof](../../proofs/no_ten_flat_mixed_covectors.pdf)
