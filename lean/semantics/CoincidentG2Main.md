# The normalized G2 corner of the coincident-scroll case

Modules: [CoincidentG2Statement.lean](../OctonionRank/LowerBound/CoincidentG2Statement.lean),
[CoincidentG2Core.lean](../OctonionRank/LowerBound/CoincidentG2Core.lean),
[CoincidentG2Main.lean](../OctonionRank/LowerBound/CoincidentG2Main.lean).
Supporting modules: [CoincidentG2Poly](CoincidentG2Poly.md), [CoincidentG2Labels](CoincidentG2Labels.md)
(also covers CoincidentG2Basis), [CoincidentG2Cases](CoincidentG2Cases.md).

## Statement
`CuspG2NormalExcluded F` (a `Prop`, `[Field F]`) and `CuspCore.g2_normal_false`
(`[CharP F 2] [IsAlgClosed F]`) say: for every `D : CuspCore F` and scalars `lam, P, Q` with
`lam ≠ 0`, `P ≠ 0`,
* `D.lB = lam • D.xB` (the plus polar root `lB` is proportional to the diagonal root `xB`; this is
  `c2(τ₀) ∥ c1(τ₀)` at `τ₀ = 0`),
* `D.mA = (lam * P) • D.xA + Q • D.lA` and `D.mB = (lam * Q) • D.xB + P • D.lA` (the minus polar roots
  forced by `Coincident` in this normal form),

we get `False`. All are equalities of covectors (`Vec 4 F = Fin 4 → F`). `P = 0` is excluded because
then `(mA, mB) = Q (lA, lB)`, the coincident scroll proper (handled by `coincident_scroll_false`).
`cuspG2_normal_excluded : CuspG2NormalExcluded F` is the same theorem as a `Prop`. The interface was
agreed with CoincidentReduce. Labels with `τₜ = 0` are allowed.

## Fields of `CuspCore` that are used
`four` (no nonzero covector kills four of the ten `rₜ`), `par1, par2, par3` (the parameter relations
`xB = τ² xA`, `lB = τ lA`, `mB = τ mA` at each label, written with `+` in characteristic 2), `splitP`
(`xA·l3² = x3·lA²`), `splitM` (`xA·m3² = y3·mA²`), `conicP`, `indepM` (`xA, xB, x3, y3` a basis),
`indepL'` (`mA, mB, m3` independent; only the consequence `m3 ∉ span(mA, mB)` is used). `indepL` is not
needed because `lam ≠ 0` is a hypothesis.

## Reduction to label values (`CuspCore.g2_normal_false`)
From `par1`: `xB(r) = τ² xA(r)`. From `par2` and `hlB`: `τ (lA(r) − λτ xA(r)) = 0`. From `par3`,
`hmA`, and `hmB`: `(P + Qτ)(lA(r) − λτ xA(r)) = 0`. When `τ = 0` the second relation and `P ≠ 0` give
`lA(r) = 0 = λτ xA(r)`. So `lA(r) = λτ xA(r)` at **every** label, including labels with `τ = 0`. Then
`mA(r) = λ(P + Qτ) xA(r)` and `mB(r) = τ mA(r)`. These label identities are the hypotheses of `g2_core`.

## `g2_core` (label-level form)
Hypotheses: ten vectors `r` with `four`; covectors `xA xB lA l3 x3 y3 mA mB m3`; parameters `τ`;
`lam ≠ 0`, `P ≠ 0`; the label identities above; `splitP`, `splitM`, `conicP`, `indepM`; and
`∀ c d, m3 ≠ c • mA + d • mB`. Conclusion `False`. Proof:
1. (Q) `l3 ∈ span(xA, xB, lA)` is impossible (`g2_conic_false`, see Labels note). (B) `xA, xB, lA`
   are independent (`g2_dependent_false`). So `xA, xB, lA, l3` is a basis (`hb`).
2. Expand `x3, y3, m3` in this basis (`g2_span4`): `x3 = cx0 xA + cx1 xB + cx2 lA + ξ l3`, and similarly
   with `η` and `μ`. Let `T = {t | xA(rₜ) ≠ 0}` and `Zₜ = l3(rₜ)/xA(rₜ)`. On `T`, `x3(r)/xA(r) = X(τ) + ξZ`
   with `X = cx0 + cx2 λ τ + cx1 τ²`. The same holds for `Y` and `M`, and `mA(r)/xA(r) = m(τ) = λ(P + Qτ)`.
   The split relations divided by `xA(r)³` give `Z² = λ²τ²(X + ξZ)` and `(M + μZ)² = m²(Y + ηZ)`.
3. Counting (`kill_card` from TwoQuadricsCoincident): labels outside `T` are killed by `xA, xB, lA`, so
   there is at most 1 and `|T| ≥ 9`. A parameter fiber of `T` is killed by `xB − e²xA` and `lA − λe xA`,
   so it has at most 2 labels. Two labels of `T` with the same `(τ, Z)` are killed by three independent
   covectors, so they coincide.
4. `g2_cases` (see Cases note) gives one of three terminal situations, closed here:
   * `Z = k(τ)` with `deg k ≤ 2` on at least four labels of `T`. Then `l3 − (k₀ xA + k₂ xB + (k₁/λ) lA)`
     kills four labels, so it is zero by `four`. This contradicts (Q).
   * `ξ = η = 0`: `x3, y3 ∈ span(xA, xB, lA)`, contradicting `indepM` (`g2_indepM_false`).
   * `μ = 0` and `M = m·k` with `deg k ≤ 1`: then `m3(r) = k₀ mA(r) + k₁ mB(r)` on `T`, so by `four`
     `m3 = k₀ mA + k₁ mB`, contradicting `indepL'`.

[Written proof](../../proofs/common_factor_diagonal_obstruction.pdf)
