# Rank counts at a null radical input for 8 + h labels

[FourCircuitRadicalThreshold.lean](../OctonionRank/LowerBound/FourCircuitRadicalThreshold.lean) packages a Schur rank argument into four integer relations. They are stated for an arbitrary number `8 + h` of local labels, so they are also available for twelve labels. [Written proof](../../proofs/null_radical_schur_obstruction.pdf), [one inactive label](../../proofs/twelve_singular_and_four_circuits.pdf)

`four_circuit_direction_pair` takes null `p, q` with `zornPolar p q = 1` and a finite set `T` of covectors, each nonzero at `p` or at `q`. It returns `w₁ = a₁p + b₁q` and `w₂ = a₂p + b₂q` such that `w₁`, `w₂`, and `w₁ + w₂` are nonnull, `zornPolar w₁ w₂ ≠ 0`, and every covector of `T` is nonzero at all three directions. It requires an infinite field of characteristic two.

`four_circuit_radical_rank_counts` assumes `L.card = 8 + h`, a nonzero null `x`, and a hyperbolic null pair `p, q` with `x` polar-orthogonal to `p` and `q`. Every label outside `L` vanishes at `x`, `p`, and `q`. Every local label inactive at `x` is nonzero at `p` or at `q`. The residues at the inactive labels cancel in every direction `a p + b q` (`hPair`, the same pairing as in `FourCircuitRadicalPencil`). Writing `dB, dC` for the dimensions of `labelKernel d.b (activeLabels d x)` and `labelKernel d.c (activeLabels d x)`, it returns natural numbers `k, u, ell` with

* `k + |activeLabels d x| = 8 + h`, so `k` is the number of local labels inactive at `x`;
* `u + 8 = ell + k + h` (determinant orders);
* `ell ≤ 2u` (polarization, using that `K₂` is additive in characteristic two);
* `ell + dB ≤ 4` and `ell + dC ≤ 4` (opposing rank bounds).

For `h = 6` and `k = 0` these give the bound `r ≥ 14`. For `h = 5` and `k = 1` they give the one-inactive bound with `r = 13, δ = 1`, once the residue hypothesis is supplied. In Lean it is an explicit premise. `four_circuit_local_inactive_card` is the counting identity relating the inactive local labels to `activeLabels`.
