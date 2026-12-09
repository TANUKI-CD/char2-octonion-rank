# Field lemmas for `CuspCore`: the split identity, the shift, `indep4`, `homog`

Module: [CuspQuarticBridgeFields.lean](../OctonionRank/LowerBound/CuspQuarticBridgeFields.lean). Over `[Field F] [CharP F 2] [IsAlgClosed F]`, for `B : BridgeIn P` and `Fr : B.Frame` ([CuspQuarticBridgeFrame](CuspQuarticBridgeFrame.md)). It imports `CuspBridgeConic` ([CuspBridgeConic](CuspBridgeConic.md)) for the conic conditions used in the next module.

## The split identity

`SideFrame.split` (hypotheses `a ≠ 0` and the common-factor condition): for `φ, ψ ⊥ a` and every label `t`,
`(ℓφ·rₜ)² (γψ·rₜ) = (ℓψ·rₜ)² (γφ·rₜ)`.
This is one minor of the split condition `g(rₜ) ∧ ℓ(rₜ)^{[2]} = 0`: the projected factor direction agrees with the polar direction. It is derived from `side_polar_prop` (`TwoQuadricsPolarRoot`) with `(γφ·rₜ)² = (φ·xₜ)(φ·yₜ)`.

## The basis shift `A ↦ A + μ²B`

For a scalar `μ`, the "A" covectors are replaced by `φA + μ²φB` (plus) and `a + μ²ψ₀` (minus). The `B` covectors `φB`, `ψ₀` are kept. The square `μ²` makes the polar roots shift by `μ` (`ℓ_semi`), while the diagonal roots shift by `μ²`.
* `γP_shift`, `γM_shift`: both shifted covectors have the same diagonal root `γ₋a + μ²γ₋ψ₀`. This becomes `xA` of `CuspCore`.
* `φA'_perp`, `ψA'_perp`: the shifted covectors still annihilate `a`, resp. `b`.
* `Indep3.shift`, `indPg_shift`, `indP_shift`, `indM_shift`: independence is preserved: `(xA, xB, x3)` independent, `(φA + μ²φB, φB, ν_{ψ₃})` independent, `(a + μ²ψ₀, ψ₀, ψ₃)` independent.

## `indep4`

For every `μ`, the four covectors `γ₋a + μ²γ₋ψ₀`, `γ₋ψ₀`, `γ₊ν_{ψ₃}`, `γ₋ψ₃` (that is, `xA, xB, x3, y3`) are linearly independent. The coefficient of `y3` must vanish by `y3_not_in_span` ([CuspQuarticBridgeIndep](CuspQuarticBridgeIndep.md)). The rest follows from `indPg_shift`. This is the field `indepM` of `CuspCore`.

## `P_r_ne_zero`, `homog`

* `P_r_ne_zero`: every square-root column `P.r t` is nonzero (from `r_four`: otherwise a covector killing three other columns would kill four).
* `homog t`: each label has a homogeneous parameter `(s₀ : s₁) ≠ 0` in the unshifted basis:
  `s₀² (γ₋ψ₀·rₜ) + s₁² (γ₋a·rₜ) = 0`, `s₀ (ℓ₊φB·rₜ) + s₁ (ℓ₊φA·rₜ) = 0`, `s₀ (ℓ₋ψ₀·rₜ) + s₁ (ℓ₋a·rₜ) = 0`.
  It applies `param_exists` ([CuspQuarticBridgeScalar](CuspQuarticBridgeScalar.md)) to the six split minors of the label. The values on the plus side are rewritten through `hA, hB`, so that both sides use the shared coordinates `γ₋a, γ₋ψ₀`. The nonvanishing hypothesis of `param_exists` comes from `kill_basis4` with `indep4 0` and `P_r_ne_zero`.

[Written proof](../../proofs/common_factor_quartic_intersection.pdf)
