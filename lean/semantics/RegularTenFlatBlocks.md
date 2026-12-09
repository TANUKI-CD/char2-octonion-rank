# Local labels, off-diagonal blocks, and diagonal frames of a regular flat

Modules: `RegularTenFlatData`, `RegularTenFlatLocal`, `RegularTenFlatBlocks`,
`RegularTenFlatDiagonal`, `RegularTenFlatSides`, `RegularTenFlatNonzero`.

In the canonical frame (`ZornRegularTenFlatCanonical d T`) the slices at `e₀` and `e₇` are the
identity on coordinates `0..3` and on `4..7`, respectively (`zorn_idempotentFirst/Last`).
`regularTenFlatFirstLocal d` is `activeLabels d e₀`, the positions with `d.a s 0 ≠ 0`.
`regularTenFlatLastLocal d` is the corresponding set for `e₇`. `regularTenFlat_local_cards` proves
that both have four labels and together give `Finset.univ \ T`. It also proves that their second and
output coefficients have rank four. The cardinalities come from rank four of the null slices
(`firstSlice_zorn_rank_at_null`). Disjointness comes from the nonnull input `e₀ + λ e₇`, where `λ`
kills a label active at both, whose slice would have rank eight on seven terms. Supports lie in the
diagonal coordinate blocks (`regularTenFlat_firstLocal_support`, `..._lastLocal_support`). Up to the
scalars `a_s0`, `a_s7` the coefficients are dual bases (`regularTenFlat_firstLocal_dual`,
`..._lastLocal_dual`).

`RegularPairedData` is the abstract output, with `T` reindexed by `T.orderEmbOfFin`.
* `α t : Vec 6 F` are the first coefficients on the six-space `X = {(0,u,v,0)}`, embedded by
  `regularTenFlatEmbed`.
* `x t`, `y t` are the second coefficient on coordinates `0..3` and the output coefficient on
  coordinates `(7,4,5,6)`. Thus `x t ⊗ y t` is the upper-right projected dyad.
* `x' t`, `y' t` are the second coefficient on `(7,4,5,6)` and the output on `0..3`, the lower-left
  projected dyad.
* `plus`/`minus` state `∑_t α_t(v) x_t yₜᵀ = zornAltPlus v` and
  `∑_t α_t(v) x'_t y'ₜᵀ = zornAltMinus v`. These are the exact off-diagonal blocks of left
  multiplication by `(0,u,v,0)` in the reindexed coordinates, computed in `zorn_embed_single_first/last`.
  In characteristic two both blocks are alternating, and `zornAltMinus` is `zornAltPlus` with `u`
  and `v` exchanged, which is Hodge duality on bivectors.
* `six` is six-label independence of the ten first coefficients, stated as: no nonzero `v` is killed
  by six of them. It follows from the six-wise independence in mode `a`, since a common zero `v`
  would add a third vector to `span{e₀,e₇}` inside a two-dimensional annihilator.

`RegularDiagonalFrames` records the two local frames `(p₁,q₁)`, `(p₂,q₂)`. These are the output and
second coefficients of the first and last local labels restricted to their blocks, so
`dot (p i) (q j) = 0` for `i ≠ j` and is nonzero for `i = j`. The fields `diag₁`, `diag₂` are the
diagonal-block cancellation: off-diagonal frame coefficients of the nonlocal diagonal blocks vanish
along `X`. Later modules do not use this cancellation. It is derived by pairing the decomposition at `(x, c_{s₁})`
with `b_{s₂}` (`regularTenFlat_first_cross_zero`).

`RegularPairedData.plusSide`/`minusSide` package each side as a `RegularSide`: the ten dyads, a
surjection `A` of `Vec 6` onto the alternating matrices, the identity `∑ α_t(v) dyad_t = A v`, and
six-label independence. `regularTenFlat_factors_ne_zero` proves that `x t, y t, x' t, y' t` are all
nonzero. A vanishing block would put the label's second (or output) coefficient in the
four-dimensional span of the local coefficients of the complementary block, making five
coefficients dependent, contrary to six-wise independence (`block_support_contradiction`).

[Written proof](../../proofs/six_label_independence_and_maximal_flats.pdf)
