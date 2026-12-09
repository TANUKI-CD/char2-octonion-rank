# No side of square type

Modules: `RegularTenFlatHodge`, `RegularTenFlatNoSquareSetup`, `RegularTenFlatNoSquare`.
Final theorem: `regularTenFlat_no_square_side : RegularTenFlatNoSquareSide F` for
`[Field F] [CharP F 2] [IsAlgClosed F]`. Every canonical regular ten-label flat has, on each
off-diagonal side, a label whose projected dyad is not symmetric (`polarPart ≠ 0`).

[Written proof](../../proofs/maximal_flat_polar_obstructions.pdf) · [Written proof](../../proofs/regular_pencil_paired_quadrics.pdf)

`hodgeAlt` is Hodge duality on alternating `4 × 4` matrices, defined by complementary index
pairs. `zornAltMinus_eq_hodge` and `zornAltPlus_eq_hodge` show that it exchanges the two
off-diagonal blocks of left multiplication, so the pairing restricts to `*` on alternating
matrices. The general theorem `RegularSide.square_pair_false` is
stated for two sides `s₁, s₂` with the same first coefficients and `s₂.A v = hodgeAlt (s₁.A v)`,
both with independent dyads and nonzero factors. It shows that `s₁` cannot have all labels square.
It is applied to (plus, minus) and to (minus, plus).

Proof.
1. Combinations of the square dyads with zero diagonal are alternating, and the same combination
   of the `s₂` dyads is their Hodge dual (`square_comb_hodge`). The diagonals of the square dyads
   span `F⁴` (`diagSig_surjective`), since otherwise a cross pair kills every dyad. Hence any
   linear function of the `s₂` combinations that vanishes on Hodge duals of alternating matrices
   factors through these diagonals (`exists_factor_through`).
2. The polar parts of the `s₂` dyads are `Λ(diag)` for a linear `Λ`. The Pfaffian of `Λ(p^[2])`
   is the square of a quadric `S(p)`, and `S` vanishes at the ten square factors, which impose
   independent conditions. So the Pfaffian vanishes on the image of `Λ`
   (`altPf_comp_eq_zero`). The polar classification of `s₂` then gives a common vector `a` for its
   nonsquare planes (`square_partner_common`).
3. Modulo `a`, the projected `s₂` dyads are symmetric of rank at most one with linear diagonals.
   This gives `π(hodgeAlt A)πᵀ = γ A γᵀ` for every alternating `A`, where `π` is the projection
   modulo `a` and `γ` is the coordinatewise square root of a `3 × 4` matrix
   (`square_pair_projection`).
4. Take `b ≠ 0` with `γ b = 0`.
   Then every `hodgeAlt (b ∧ w)` is `a ∧ z(w)`. Since `hodgeAlt (b ∧ w)` annihilates `b`, either
   `a·b ≠ 0` and all these duals vanish, or `a·b = 0` and all `z(w)` lie in the hyperplane
   `b^⊥`. In the second case four vectors `a, z(w₁), z(w₂), z(w₃)` in a three-dimensional space give
   a dependency among three independent duals. Both are impossible.
