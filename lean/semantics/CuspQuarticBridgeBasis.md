# Three-term independence and its transport through `γ` and `ℓ`

Module: [CuspQuarticBridgeBasis.lean](../OctonionRank/LowerBound/CuspQuarticBridgeBasis.lean). Over `[Field F]`, with `[CharP F 2] [IsAlgClosed F]` for the side-frame lemmas. The module docstring describes the bridge frame (`p₁ = γ₋a = γ₊φA`, …). That frame is built in [CuspQuarticBridgeFrame](CuspQuarticBridgeFrame.md). This module contains only the linear-algebra tools.

## `Indep3`

`Indep3 u v w` says `c₀u + c₁v + c₂w = 0 → c₀ = c₁ = c₂ = 0`, three-term linear independence written with explicit scalars. `Indep3.linearIndependent` converts it to `LinearIndependent F ![u, v, w]`, the form used in the fields of `CuspCore`. `dot_lin3` expands `dot` of a three-term combination.

## Side-frame lemmas (for `Q : SideFrame P s a`)

* `γ_lin3'`: `γ(c₀u + c₁v + c₂w) = c₀γu + c₁γv + c₂γw` for `u, v, w ⊥ a`.
* `γ_indep3` (hypotheses `s.α = P.α`, `a ≠ 0`): independent covectors in `a^⊥` have independent diagonal roots. This follows from `γ_inj` ([CuspQuarticBridgeInj](CuspQuarticBridgeInj.md)).
* `indep3_of_γ`: conversely, covectors in `a^⊥` with independent diagonal roots are independent. This needs only linearity.
* `ℓ_zero`, `ℓ_smul` (`ℓ(c²ψ) = c·ℓψ`), `ℓ_lin3` (`ℓ(c₀²u + c₁²v + c₂²w) = c₀ℓu + c₁ℓv + c₂ℓw`): consequences of the semilinearity `ℓ_semi`.
* `ℓ_indep3` (hypotheses `a ≠ 0`, the common-factor condition, `finrank s.polarSpan = 3`): independent covectors in `a^⊥` have independent polar roots. A relation `∑ cᵢ ℓ(uᵢ) = 0` is `ℓ(∑ cᵢ² uᵢ) = 0`, so `∑ cᵢ² uᵢ = 0` by `ℓ_inj`, and then each `cᵢ² = 0`.

These lemmas give the fields `indepL` and `indepL'` of `CuspCore` and the plus-side independences in [CuspQuarticBridgeFields](CuspQuarticBridgeFields.md).

[Written proof](../../proofs/common_factor_diagonal_obstruction.pdf)
