# Bridge from the decomposition to `CuspCore`

Modules, in dependency order: `CuspQuarticBridgeSide`, `BridgeHodge`, `BridgeIn`, `BridgeKer`, `BridgeClaimA`, `BridgeClaimA2`, `BridgeInj`, `BridgeBasis`, `BridgeFrame`, `BridgeIndep`, `BridgeScalar`, `BridgeFields`, `BridgeBuild`. Hypotheses: `[Field F] [CharP F 2] [IsAlgClosed F]`.

## Inputs
* `SideFrame P s a` (built by `exists_sideFrame` from TwoQuadrics' `side_roots`) consists of:
  * diagonal roots `γ`, with `(φ·x)(ψ·y) = (γφ·r)(γψ·r)` for `φ,ψ ⊥ a`;
  * polar roots `ℓ`, with `(χ·x)(φ·y)+(φ·x)(χ·y) = (ℓφ·r)²` for a fixed `χ` with `χ·a ≠ 0`.
* `BridgeIn P` consists of:
  * the common factors `a` (plus) and `b` (minus), with `a·b = 0`;
  * the kernel inclusion of `regularTenFlat_commonFactor_incidence`;
  * side frames on both sides;
  * `w` with `b·w = 1`;
  * the common-factor conditions and `finrank polarSpan = 3` on both sides.

## Main steps
* `hodge_partner` (a char-2 polynomial identity) says `bil(zornAltMinus v)(a,ψ) = bil(zornAltPlus v)(b, cross3 w a ψ)` for `ψ ⊥ b`. Consequences:
  * `hodgeX`: `X(γ₋a, γ₋ψ) = X(γ₊b, γ₊ν_ψ)` on the six-space;
  * `hodge_label`: the label-level Hodge quadric.
* **Claim A** (`BridgeIn.claimA`): there is `ψ₀ ⊥ b`, independent of `a`, such that `γ₋a ∧ γ₋ψ₀ = γ₊b ∧ γ₊ν(ψ₀)`. If the two Hodge polar forms of a basis were independent:
  * the range of `X` would be their common annihilator, of dimension 4;
  * `ker X` would equal `V_Z`, which has dimension ≤ 2 (`finrank_VZ`);
  * `K₊ ∧ K₋`, and then `K₊ ∧ m`, would lie in the range and therefore in the kernel (`mem_VZ`). This is a contradiction.

  So the two explicit Hodge quadrics are always dependent.
* `exists_frame` gives the shared plane `P = span(γ₋a, γ₋ψ₀) = span(γ₊φA, γ₊φB)` and matched bases. It adds a third minus covector `ψ₃` and its Hodge partner `ν₃`, and proves the independence of `γ₋a, γ₋ψ₀, γ₊ν₃`.
* `y3_not_in_span` shows the two diagonal-root spaces differ. Otherwise the codimension-≤3 space of `v` with `X v` vanishing on the common space would lie in `V_Z`.
* Injectivity:
  * `γ_inj`;
  * `ℓ_inj`, which uses the three-dimensional polar span: the polar span equals `{a∧u}`;
  * `ν_inj`, which uses `zornAltMinus_onto`.
* `homog` and `param_exists` give each label a homogeneous parameter, by a case analysis on vanishing coordinates. `exists_core` then chooses a shift `A ↦ A + μ²B` so that all parameters are finite, and fills every `CuspCore` field. The conic conditions come from `side_no_conic` (`CuspBridgeConic`).

## Per-module notes
[CuspQuarticBridgeHodge](CuspQuarticBridgeHodge.md), [CuspQuarticBridgeIn](CuspQuarticBridgeIn.md), [CuspQuarticBridgeKer](CuspQuarticBridgeKer.md), [CuspQuarticBridgeClaimA](CuspQuarticBridgeClaimA.md), [CuspQuarticBridgeClaimA2](CuspQuarticBridgeClaimA2.md), [CuspQuarticBridgeInj](CuspQuarticBridgeInj.md), [CuspQuarticBridgeBasis](CuspQuarticBridgeBasis.md), [CuspQuarticBridgeFrame](CuspQuarticBridgeFrame.md), [CuspQuarticBridgeIndep](CuspQuarticBridgeIndep.md), [CuspQuarticBridgeScalar](CuspQuarticBridgeScalar.md), [CuspQuarticBridgeFields](CuspQuarticBridgeFields.md), [CuspQuarticBridgeBuild](CuspQuarticBridgeBuild.md).
