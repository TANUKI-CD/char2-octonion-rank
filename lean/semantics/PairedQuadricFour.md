# Consequences of a four-dimensional polar span

Module `PairedQuadricFour`. [Lean source](../OctonionRank/LowerBound/PairedQuadricFour.lean)

All statements concern one side `s : RegularSide F` (see
[RegularTenFlatSide.lean](../OctonionRank/LowerBound/RegularTenFlatSide.lean)): ten coefficient
covectors `s.α t ∈ F⁶`, ten dyads `s.dyad t = x_t y_tᵀ` (4 × 4), and the evaluation
`s.A v = Σ_t (α_t · v) dyad_t`. Every `s.A v` is alternating, and every alternating matrix is
some `s.A v`. `s.combSig c = Σ_t c_t dyad_t` is the combination with coefficients `c : Fin 10 → F`.
`polarPart M = M + Mᵀ`, and `s.polarSpan` is the span of the ten polar parts.

The quotient of the dyad span `J` by the alternating matrices is the four-dimensional space `W`,
and a four-dimensional polar image is identified with `W`. The lemmas below establish that
identification. [Written proof](../../proofs/regular_pencil_paired_quadrics.pdf)

## Main statements

* `combSig_mem_dyadSpan`: every combination lies in the dyad span. Bookkeeping.
* `alt_of_polar_zero_four (hind : LinearIndependent F s.dyad) (h4 : finrank F s.polarSpan = 4)`:
  an element `M` of the dyad span with `polarPart M = 0` is alternating.
  * Proof: otherwise `Alt ⊕ ⟨M⟩` is a seven-dimensional subspace of the dyad span killed by the
    polar map, and `finrank_polarSpan_le_of_ker` (dyad span of dimension 10) bounds the polar span
    by `10 - 7 = 3`, contradicting `h4`.
  * Meaning: the polar map `J → Alt`-quotient is injective on `J / Alt`, so `W ≅ U` (the polar
    image) when `dim U = 4`. Characteristic two enters because `polarPart` kills alternating
    matrices only there.
* `exists_coef_of_alt (hind)`: if `combSig c` is alternating, then `c` is a coefficient vector,
  `c_t = α_t · v` for some `v ∈ F⁶`. Proof: `s.onto` gives `v` with `s.A v = combSig c`, and
  linear independence of the dyads compares coefficients. This says the relations among the ten
  points of `W` are exactly the coefficient vectors `t ↦ α_t · v`.
* `factor_of_four (hind) (h4) (g) (hg)`: a linear map `g` on 4 × 4 matrices that kills all
  alternating matrices satisfies `g (dyad t) = g' (polarPart (dyad t))` for a linear `g'`. So every
  functional on dyads killing `Alt` factors through the polar parts.
* `combSig_pair s₁ s₂ hα Ψ hA hind₁ c hc`: if two sides share the coefficients `α` and
  `s₂.A v = Ψ (s₁.A v)` for all `v`, then for every `c` with `s₁.combSig c` alternating,
  `s₂.combSig c = Ψ (s₁.combSig c)`. In other words, the pairing `Φ : J₊ → J₋` restricts to `Ψ`
  on alternating matrices, read on combinations.

## Hypotheses

`hind` and `h4` are premises; they are later supplied by `RegularSide.SmoothSide` and
`RegularSide.ConeSide` (fields `ind` and `four`, see [PairedQuadricPairedSides.md](PairedQuadricPairedSides.md)).
`[CharP F 2]` is needed only for `alt_of_polar_zero_four` and `factor_of_four`.

## Remarks

`factor_of_four` and `combSig_pair` are not used by later modules. The two-sided variant actually
used is `RegularSide.factor_cross` in [PairedQuadricSmoothSide.md](PairedQuadricSmoothSide.md), which
factors functionals of the *paired* side's dyads through the polar parts of the four-dimensional
side. `alt_of_polar_zero_four` and `exists_coef_of_alt` are used widely (smooth, cone, and
cone-pair modules).
