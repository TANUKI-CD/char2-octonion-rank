# The coincident-scroll case of CuspCore is impossible

[CoincidentReduceMain.lean](../OctonionRank/LowerBound/CoincidentReduceMain.lean).

Main theorem:
```
theorem CuspCore.coincident_false [CharP F 2] [IsAlgClosed F] (D : CuspCore F)
    (h : D.Coincident) : False
```
`CuspCore` (CuspQuarticCore) is the abstract normalized data of the common-factor branch of the regular
ten-flat; `D.Coincident` means `cross3 (c₁ τ) (c₂ τ) (c₃ τ) = 0` for every `τ ∈ F`, i.e. the three
parameter covectors `c₁ = xB + τ²xA`, `c₂ = lB + τlA`, `c₃ = mB + τmA` are dependent for every `τ` (the
curve `ρ` vanishes identically). This is the case left open by `CuspCore.normal_form`
(`¬ D.Coincident`); together they give the cuspidal normal form.

Structure:
* `coincident_cases` (`[CharP F 2] [Infinite F]`): under `Coincident`, either `mA = c lA ∧ mB = c lB`,
  or the `G2` corner at a finite `μ`:
  `lB + μ lA = λ (xB + μ² xA)`, `mA = λP xA + Q lA`, `mB + μ mA = λQ (xB + μ² xA) + P lA`, `λ, P ≠ 0`,
  or the `G2` corner at `∞`: `lA = λ xA`, `mA = λP xA + Q lB`, `mB = λQ xB + P lB`, `λ, Q ≠ 0`.
  Proof: coordinates in the basis `(xA, xB, x3, y3)` (`cross3_coords_zero`), the scalar analysis
  `coord_cases` ([note](CoincidentReduceScalar.md)), and the plane branch `plane_prop`
  ([note](CoincidentReduceDimTwo.md)).
* `prop_false`: proportional pencils contradict `coincident_scroll_false` (TwoQuadricsCoincident); the
  minors `p1`, `p3`, `m2` it needs follow from `par1/par2/par3` and the splits (`split_p1`, `split_p3`).
* `coincident_false_of_g2 (hG2 : CuspG2NormalExcluded F)`: the finite `G2` case is moved to `τ = 0` by
  `D.mobius 1 0 μ 1` (`τ' = τ + μ`), the case at `∞` by `D.mobius 0 1 1 s` (`τ' = 1/(τ + s)`) with `s`
  chosen so that no label has `τₜ = s` (possible since `F` is infinite); in both cases the new `CuspCore`
  satisfies the `τ₀ = 0` normal form `lB = λ xB`, `mA = λP xA + Q lA`, `mB = λQ xB + P lA`,
  `P ≠ 0` (at `∞`: `P' = Q`, `Q' = P + sQ`), excluded by `CuspG2NormalExcluded`.
* `coincident_false`: instantiate with `cuspG2_normal_excluded` (CoincidentG2Main).

Remarks:
1. The `G2` corner is normalized to `τ₀ = 0`, not to `τ₀ = ∞`: a label with `τₜ = τ₀` would be sent to
   `τ' = ∞`, which `CuspCore` (finite `τ : Fin 10 → F`) cannot represent, while `τ₀ = 0` is always reachable
   with finite parameters.
2. In the branch where `lA, lB` or `mA, mB` lie in `span(xA, xB)`, both pairs lie there under `Coincident`.
   Three labels per root are possible, and the branch is handled by a common-root argument.
Axioms of `CuspCore.coincident_false`: `[propext, Classical.choice, Quot.sound]`.

[Written proof](../../proofs/common_factor_diagonal_obstruction.pdf)
