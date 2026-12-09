# Side-level tools for a smooth side

Module `PairedQuadricSmoothSide`. [Lean source](../OctonionRank/LowerBound/PairedQuadricSmoothSide.lean)

This module supplies the translation from a `RegularSide` whose polar parts are of smooth type to
the abstract node data `SmoothNodes` (the translation itself, `SmoothSide.nodes`, is in
`PairedQuadricSmoothSideNodes`, see [PairedQuadricPairedSides.md](PairedQuadricPairedSides.md)).

## Definitions

* `blockU M = [[M₀₂, M₀₃], [M₁₂, M₁₃]]`: the mixed block, rows indexed by `P = ⟨e₀, e₁⟩`, columns
  by `Q = ⟨e₂, e₃⟩`. For a smooth-type polar part `x ∧ y ∈ P ∧ Q`, this is the node `u t`.
* `embedSmooth u`: the alternating matrix with mixed block `u` and zero pure blocks. By
  `embedSmooth_blockU`, it inverts `blockU` on alternating matrices with `SmoothPolar`. So `blockU`
  identifies `P ∧ Q` with 2 × 2 matrices, and `det ∘ blockU` is the Pfaffian there.
* `diagPair i j D = (Dᵢᵢ, Dⱼⱼ)`. For a dyad `x yᵀ`, the diagonal entries `xᵢyᵢ` are the
  coefficients of `Xᵢ²` in the split quadric `(x·X)(y·X)`, i.e. the square coefficients. `diagPair_alt`: it kills alternating matrices.

## Statements

* `RegularSide.factor_cross s₁ s₂ (hα : ∀ t, s₂.α t = s₁.α t) hind₁ (h4 : finrank s₁.polarSpan = 4)
  g hg`: a linear map `g` killing alternating matrices satisfies
  `g (s₂.dyad t) = g' (polarPart (s₁.dyad t))` for some linear `g'`.
  * Only the shared coefficients are used, not the Hodge pairing. A combination `c` with zero
    `s₁`-polar part is `s₁`-alternating (`alt_of_polar_zero_four`), hence a coefficient vector
    (`exists_coef_of_alt`), hence `s₂.combSig c = s₂.A v` is alternating and killed by `g`.
  * Meaning: any functional of the paired side's dyads that kills `Alt` is a function on the
    common quotient `W`, which the four-dimensional side identifies with its polar span. This is
    why the square coefficient maps are linear on `W`, and it underlies the comparisons of two
    sides.
  * With `s₂ = s₁` it gives the square-coefficient maps `LP, LQ` of a smooth side
    (`SmoothSide.exists_LP`, `exists_LQ`).
  * It is also used in the cone, cone-common-factor, smooth-cone, and cone-pair modules.
* `smooth_splitP s hind hx hy h4 t hs v hv`: let the polar part at `t` be of smooth type, and let
  `v` be a left kernel vector of its mixed block. Then `v₀² (x₀y₀) + v₁² (x₁y₁) = 0`.
  * Meaning: the square coefficients on `P` of the split quadric at node `t` satisfy the split
    equation `F`.
  * Proof: in characteristic two, with `M₀₁ = x₀y₁ + x₁y₀ = 0`, the left side equals
    `(v·x_P)(v·y_P)`. If `v·x_P ≠ 0`, the two factors are proportional and the polar part
    vanishes. That contradicts `polarPart_ne_zero_of_four`, which needs `hind, hx, hy, h4`.
* `smooth_splitQ`: the same for `Q`, with a right kernel vector and the diagonal entries `2, 3`.

## Hypotheses

`hx, hy` (nonzero factors), `hind` (independent dyads), `h4` (four-dimensional polar span), and
`hs` (smooth type) are exactly the fields of `RegularSide.SmoothSide`. The orientation is fixed:
`P` is the row space `{0,1}` and `Q` the column space `{2,3}` of `blockU`. `splitP` uses left
kernels and `splitQ` right kernels, matching the `SmoothNodes` fields.

[Written proof](../../proofs/regular_pencil_paired_quadrics.pdf)
