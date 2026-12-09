# The bridge frame from Claim A (`Frame`, `exists_frame`)

Module: [CuspQuarticBridgeFrame.lean](../OctonionRank/LowerBound/CuspQuarticBridgeFrame.lean). Over `[Field F] [CharP F 2] [IsAlgClosed F]`, for `B : BridgeIn P` ([CuspQuarticBridgeIn](CuspQuarticBridgeIn.md)). It turns Claim A ([CuspQuarticBridgeClaimA2](CuspQuarticBridgeClaimA2.md)) into matched coordinates on the two sides.

## Preliminary lemmas

* `pair_indep_two`: `c p + d q = 0` with `p, q` pair-independent forces `c = d = 0`.
* `ν_w`: `ν_ψ · w = 0`, because `ν_ψ = cross3 w a ψ` annihilates `w`.
* `ν_inj`: if `ψ ⊥ b` and `ν_ψ = 0`, then `ψ = c a` for some `c`. Proof: otherwise `a, ψ` are pair-independent. Choose dual vectors `u, u'` and, by `zornAltMinus_onto`, some `v` with `zornAltMinus v = u ∧ u'`. Then `hodge_partner` gives `1 = bil (zornAltMinus v) a ψ = bil (zornAltPlus v) b 0 = 0`. So the Hodge partner map `b^⊥ / a → a^⊥` is injective.
* `exists_third`: given `ψ₀ ⊥ b` independent of `a`, there is `ψ₃ ⊥ b` with `Indep3 a ψ₀ ψ₃`. So `a, ψ₀, ψ₃` is a basis of `b^⊥`.

## `Frame`

A `B.Frame` consists of:
* minus covectors `ψ₀, ψ₃` (annihilating `b`) and plus covectors `φA, φB` (annihilating `a`);
* `hA : γ₊φA = γ₋a` and `hB : γ₊φB = γ₋ψ₀`. The two diagonal-root spaces share the plane `span(γ₋a, γ₋ψ₀)`, and the basis vectors are literally equal on the two sides;
* scalars `α', β'` with `hq : γ₊b = α' γ₋a + β' γ₋ψ₀`, the coordinates of the plus root of `b` in the shared plane;
* `indM : Indep3 a ψ₀ ψ₃` (a basis of `b^⊥`);
* `indPg : Indep3 (γ₋a) (γ₋ψ₀) (γ₊ν_{ψ₃})`. With `hA, hB`, this says that `φA, φB, ν_{ψ₃}` have independent plus roots, so they form a basis of `a^⊥`.

The plus third coordinate is the Hodge partner `ν_{ψ₃}` of the minus third covector. That choice is what makes the Hodge quadric of `ψ₃` pair `x3 = γ₊ν_{ψ₃}` with `y3 = γ₋ψ₃` in `CuspCore.hodge`.

## `exists_frame : Nonempty B.Frame`

Proof outline:
1. From `claimA`: `ψ₀` with `p₁ ∧ p₂ = q₁ ∧ q₂`, where `p₁ = γ₋a`, `p₂ = γ₋ψ₀`, `q₁ = γ₊b`, `q₂ = γ₊ν_{ψ₀}`.
2. `p₁, p₂` are pair-independent, by `γ_inj` on the minus side and the independence of `a, ψ₀`. Hence `p₁ ∧ p₂ ≠ 0`, and so `q₁, q₂` are pair-independent too.
3. Applying the equal bivectors to dual vectors expresses `p₁, p₂` in terms of `q₁, q₂` and `q₁` in terms of `p₁, p₂` (`ep1`, `ep2`, `eq1`). So the two planes coincide.
4. `φA`, `φB` are the corresponding combinations of `b` and `ν_{ψ₀}`. Linearity of `γ₊` gives `hA`, `hB`, and `eq1` gives `hq`.
5. `ψ₃` comes from `exists_third`. For `indPg`, a relation `c₀p₁ + c₁p₂ + c₂γ₊ν_{ψ₃} = 0` lifts by `γ_inj` to a relation among `φA, φB, ν_{ψ₃}`. Pairing with `w` (where `b·w = 1` and `ν·w = 0`) shows that the coefficient of `b` vanishes. The rest is `ν` of a minus covector, so `ν_inj` and `indM` give `c₂ = 0`, and then `pair_indep_two` gives `c₀ = c₁ = 0`.

[Written proof](../../proofs/common_factor_quartic_intersection.pdf)
