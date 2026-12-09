# The degenerate plane branch of the coincident scroll

[CoincidentReduceDimTwo.lean](../OctonionRank/LowerBound/CoincidentReduceDimTwo.lean).

`CuspCore.plane_prop (D : CuspCore F)` (`[Field F]`, no characteristic hypothesis): if
`lA = a₀xA + a₁xB`, `lB = b₀xA + b₁xB`, `mA = p₀xA + p₁xB`, `mB = q₀xA + q₁xB` (all four polar roots lie in
the plane `⟨xA, xB⟩` shared by the two diagonal-root triples), then `∃ c, mA = c • lA ∧ mB = c • lB`.
The conclusion feeds `coincident_scroll_false`, so this branch is excluded. Labels are counted with their
index `t : Fin 10` (proportional labels never occur: `four`).

Proof (this REPAIRS the TwoQuadrics sketch, which claimed "≤ 2 labels per τ, ≤ 3 for one, ≤ 2 in
`ker(xA, xB)`, total ≤ 9"; in this branch all three of `c₁(e), c₂(e), c₃(e)` are proportional at each
root `e`, so a parameter value can carry 3 labels and that count gives only 11):
* `card_xA_zero`: by `par1`, `xA(rₜ) = 0` forces `xB(rₜ) = 0`; two independent covectors kill at most
  two labels (`kill_card`).
* `card_same_param`: labels with the same parameter `e` are killed by `c₁(e) = xB + e²xA ≠ 0`, so at
  most three (`kill_four`).
* `three_params`: hence (10 ≥ 2 + 8, 8 > 3 + 3) there are labels `t₁, t₂, t₃` with `xA(rₜ) ≠ 0` and
  pairwise distinct parameters.
* `cubic_root`: at a label with `xA(r) ≠ 0`, `par2` (resp. `par3`) with `xB(r) = -τ²xA(r)` says
  `Φ(τ) = b₀ + a₀τ - b₁τ² - a₁τ³ = 0` (resp. `Ψ(τ) = q₀ + p₀τ - q₁τ² - p₁τ³ = 0`).
* So `Φ, Ψ` (degree ≤ 3) have three distinct common roots. `a₁ ≠ 0` (otherwise `Φ` is a quadratic with
  three roots, so `a₀ = 0` and `lA = 0`, contradicting `indepL`); with `c = p₁/a₁`, `Ψ - cΦ` is a
  quadratic with three roots (`quad_zero_of_three`), hence zero: `(p, q) = c(a, b)`.

[Written proof](../../proofs/common_factor_diagonal_obstruction.pdf)
