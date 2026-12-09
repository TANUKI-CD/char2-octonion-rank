# One off-diagonal side of a regular ten-label flat

Module: [RegularTenFlatSide.lean](../OctonionRank/LowerBound/RegularTenFlatSide.lean).
This is the first module of Part A (independence of the projected dyads). The group note is
[RegularTenFlatIndependent.md](RegularTenFlatIndependent.md). The concrete sides come from
[RegularTenFlatBlocks.md](RegularTenFlatBlocks.md).

## Definitions

`IsAltMatrix M` means `M i i = 0` for all `i` and `M i j = M j i` for all `i, j`. In
characteristic two these are exactly the alternating `4 × 4` matrices. The definition itself
carries no characteristic assumption. Every theorem that uses it as "alternating" assumes
`CharP F 2`, and the sides built from the Zorn tensor live over such a field.

`RegularSide F` is the abstract form of one off-diagonal block. Its fields are:
* `α : Fin 10 → Vec 6 F`, the first coefficients of the ten flat labels on the six-space `X`.
  The value `dot (α t) v` is the evaluation `α_t(v)`.
* `x, y : Fin 10 → Vec 4 F`, the two factors of the projected dyad `x_t yₜᵀ`.
* `A : Vec 6 F → Matrix`, the off-diagonal block of left multiplication by `v`.
* `sum`: `∑_t α_t(v) x_t i y_t j = A v i j` for every `v` and every entry `(i, j)`.
* `alt`: every `A v` is alternating.
* `onto`: every alternating matrix is some `A v`.
* `six`: for every six-element set `S` of labels, a `v` killed by all `α_t`, `t ∈ S`, is zero.

The labels are positions `Fin 10`, the ten flat labels in the order of `T.orderEmbOfFin`.
Equal factors at different labels count separately. `six` is the six-label independence of the
ten first coefficients, as in `RegularPairedData.six`. `plusSide` and `minusSide` instantiate
this structure with `(x, y, zornAltPlus)` and `(x', y', zornAltMinus)`.

`matrixPairing Φ M = ∑ᵢⱼ Φᵢⱼ Mᵢⱼ` pairs a matrix with a coefficient matrix. It is the general
linear functional on `4 × 4` matrices.

## Theorems

* `pairing_A`: a functional evaluated on `A v` equals `∑_t α_t(v) Φ(dyad_t)`. This is `sum`,
  rearranged.
* `exists_dyad_pairing_ne_zero`: a functional that is nonzero on some alternating matrix is
  nonzero on some dyad. This is the cross-functional criterion: the alternating
  matrices lie in the span of the dyads, by `onto` and `sum`.
* `exists_dual_evaluation`: for a six-element `S` and `t₀ ∈ S` there is `v` with
  `α_t(v) = δ_{t t₀}` on `S`. By `six`, evaluation on `S` is an injective map `F⁶ → F^S`, and
  both sides have dimension 6.
* `relation_eq_zero`: let `g : Fin 10 → F` satisfy `∑_t g_t α_t(v) = 0` for every `v`, that is
  `∑ g_t α_t = 0`, and let `g` vanish on four labels. Then `g = 0`. Evaluate at the dual vector
  of each remaining label among the complementary six.
* `pairing_eq_zero_of_four`: a functional that kills all alternating matrices and four dyads
  kills all ten. Its values on the dyads form a relation `g`, by `pairing_A`, and that relation
  has four zeros.

[Written proof](../../proofs/six_label_independence_and_maximal_flats.pdf)
