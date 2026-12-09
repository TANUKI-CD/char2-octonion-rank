# Support facts for the first diagonal block

[TwoQuadricsSupport.lean](../OctonionRank/LowerBound/TwoQuadricsSupport.lean) and
[TwoQuadricsForms.lean](../OctonionRank/LowerBound/TwoQuadricsForms.lean) formalize a nonvanishing statement for the off-diagonal entries of the first diagonal block. The
final proof does not use it.

Setting. `h : ZornRegularTenFlatCanonical d T` is the canonical regular ten-label flat (six-wise
independence in all three modes, `T` ten labels whose first coefficients vanish at `e₀ = Pi.single 0 1`
and `e₇ = Pi.single 7 1`). `regularTenFlatFirstLocal d = activeLabels d e₀` and
`regularTenFlatLastLocal d = activeLabels d e₇` are the two groups of four local labels. The
paired data `P = regularTenFlatPairedData h` lists the flat labels by `T.orderEmbOfFin`; `P.x t` is the
second coefficient of flat label `t` restricted to coordinates `0..3`, `P.y' t` its output coefficient on
`0..3`. The frame `D = regularTenFlatDiagonalFrames h` has `D.p₁ i` = output coefficient and `D.q₁ j` =
second coefficient of the `i`-th (resp. `j`-th) first-local label, on coordinates `0..3`. So
`dot (P.x t) (D.p₁ i)` is the block coordinate `x_{i,t}` and `dot (P.y' t) (D.q₁ j)` is `w_{j,t}`.

`twoQuadrics_c_active_ge_eight`: for a first-local label `s`, the output vector `d.c s`, used as a
second-mode input (`activeVectorLabels d.b (d.c s)`, the labels `u` with `dot (d.b u) (d.c s) ≠ 0`),
has at least eight active labels. If it had at most seven, it would be null (`zorn_second_null_of_card_lt`)
and hence exactly four-active (`zorn_sixWise_null_second_card`, which uses six-wise independence). A
four-active second input meets the support of every four-active first input
(`zorn_short_first_second_meet`); the first input `e₇` has support `LastLocal`, of size four. But first-local
output vectors live on coordinates `0..3` and last-local second vectors on `4..7`
(`twoQuadrics_last_first_dot`), so the supports are disjoint. `twoQuadrics_b_active_ge_eight` is the
same for `d.b s` as an output-mode input, using `zorn_short_first_third_meet`.

`twoQuadrics_x_support h i : 7 ≤ #{t | dot (P.x t) (D.p₁ i) ≠ 0}` and
`twoQuadrics_y_support h j : 7 ≤ #{t | dot (P.y' t) (D.q₁ j) ≠ 0}`: among the active labels of the
covector, the only local one is the label itself (duality of the first-local frame,
`regularTenFlat_firstLocal_dual`; last-local labels are inactive), and on a flat label the activity is
exactly the block coordinate (`regularTenFlat_dot_first_block`). Labels are counted as indices `t : Fin 10`
of the flat, so proportional labels are counted separately.

`twoQuadrics_r_four`, `twoQuadrics_zero_card_le_three`: a nonzero covector `l` vanishes at no four of
the square-root columns `P.r t` (via `w_four`, since `(l·rₜ)² = l^[2]·wₜ` in characteristic two).

`twoQuadrics_ell_support`: for forms `ℓ` as produced by `diag_entry_forms`
(`(p₁ᵢ·xₜ)(q₁ⱼ·y'ₜ) = (ℓᵢⱼ·rₜ)²`, `i ≠ j`), each `ℓᵢⱼ` is nonzero and vanishes at at most three
columns. The zero set of `ℓᵢⱼ·rₜ` lies in the union of the zero sets of the two block coordinates
(at most three labels each), so it misses some label and `ℓᵢⱼ ≠ 0`; then `twoQuadrics_zero_card_le_three`
applies.
