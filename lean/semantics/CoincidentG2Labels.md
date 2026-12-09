# Linear-algebra helpers and the terminal lemmas (Q), (B) of the G2 corner

Modules: [CoincidentG2Basis.lean](../OctonionRank/LowerBound/CoincidentG2Basis.lean),
[CoincidentG2Labels.lean](../OctonionRank/LowerBound/CoincidentG2Labels.lean). Used by
[CoincidentG2Main](CoincidentG2Main.md).

## Basis helpers
* `g2_dot_comb4`, `g2_dot_comb3`, `g2_dot_sub_smul`: `dot` is linear in the covector.
* `g2_span4`: four linearly independent covectors (`![u0,u1,u2,u3]`) span `Vec 4 F`. Every `v` equals
  `c0•u0 + c1•u1 + c2•u2 + c3•u3` (via `basisOfLinearIndependentOfCardEqFinrank`).
* `g2_indep_shift3`, `g2_indep_shift2`, `g2_indep_first3`: if `u0..u3` are independent, so are
  `u1 − s u0, u2 − t u0, u3 − w u0`, their first two, and `u0, u1, u2`.
* `g2_four_zero`: a covector killing at least four labels (any finset with `4 ≤ card`) is zero. This
  is `four` applied to a four-element subset.
* `g2_quad_poly`: a polynomial of degree at most 2 with given evaluation `c0 + c1 s + c2 s²`.
  `g2_quad_eq_zero`: the coefficients of `C c0 + C c1 X + C c2 X² = 0` vanish.

## `g2_fiber_pow`
If `f ≠ 0` vanishes at `τₜ` for every `t ∈ T` and every parameter fiber of `T` has at most `n`
labels, then `|T| ≤ n · deg f`. This applies `g2_card_le_natDegree` to `fⁿ`.

## (Q) `g2_conic_false` (characteristic 2)
Hypotheses: at every label, `xB(r) = τ² xA(r)` and `lA(r) = λτ xA(r)` with `λ ≠ 0`; the split relation
`xA·l3² = x3·lA²`; the plus no-conic condition `conicP` (exactly the `CuspCore` field); and
`l3 = c0 xA + c1 xB + c2 lA`. Then `l3(r)² = c0² xA² + c1² xB² + c2² λ² xA xB` (char 2, using
`lA² = λ² τ² xA² = λ² xA xB`). The split relation becomes the conic relation
`c0² xA² + c1² xB² + c2² λ² xA xB + λ² xB x3 = 0` at every label. When `xA(r) ≠ 0`, divide by `xA(r)`.
When `xA(r) = 0`, also `xB(r) = 0` and the relation is trivial. `conicP` forces the `xB x3`
coefficient `λ²` to vanish, a contradiction. In the written plan this one lemma covers both the
"`l3` affine in `τ`" leaf (contradicting `indepL`) and the "`l3` quadratic" leaf (`conicP`).

## (B) `g2_dependent_false`
With the same label identities, `xA ≠ 0`, `xB − e xA ≠ 0` for all `e` (both from `indepM`), a
nontrivial relation `g0 xA + g1 xB + g2 lA = 0` is impossible. At each label
`xA(r)·f(τ) = 0` with `f = g0 + g2 λ τ + g1 τ²`, and `f ≠ 0` because `λ ≠ 0`. Labels with
`xA(r) = 0` are killed by `xA`, so there are at most 3. Labels with `xA(r) ≠ 0` have `f(τ) = 0`, with
at most 3 per fiber (killed by `xB − e² xA`). By `g2_fiber_pow` there are at most `3·2 = 6` of them.
Since `3 + 6 < 10`, this is a contradiction. (CoincidentReduce noted that "≤ 2 labels per τ" can fail
when `lA, lB ∈ span(xA, xB)`. Here only "≤ 3 per fiber" is used.)

[Written proof](../../proofs/common_factor_diagonal_obstruction.pdf)
