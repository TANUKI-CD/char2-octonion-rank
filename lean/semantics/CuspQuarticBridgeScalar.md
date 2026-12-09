# Scalar lemmas: the homogeneous parameter of a label

Module: [CuspQuarticBridgeScalar.lean](../OctonionRank/LowerBound/CuspQuarticBridgeScalar.lean). Pure scalar algebra over `[Field F] [CharP F 2] [IsAlgClosed F]`, plus one linear-algebra lemma.

## `param_exists`

Inputs are the values at one label (the bridge passes `dot (·) (P.r t)`):
* `X₁, X₂, X₃`: the plus diagonal roots `γ₋a = γ₊φA`, `γ₋ψ₀ = γ₊φB`, `γ₊ν_{ψ₃}`;
* `Y₃ = γ₋ψ₃`;
* `L₁, L₂, L₃`: the plus polar roots `ℓ₊φA, ℓ₊φB, ℓ₊ν_{ψ₃}`;
* `M₁, M₂, M₃`: the minus polar roots `ℓ₋a, ℓ₋ψ₀, ℓ₋ψ₃`.

Hypotheses: the six split relations `Xᵢ Lⱼ² = Xⱼ Lᵢ²` (plus side, indices 1, 2, 3) and `X₁M₂² = X₂M₁²`, `X₁M₃² = Y₃M₁²`, `X₂M₃² = Y₃M₂²` (minus side, with `X₁, X₂, Y₃` as its diagonal roots), and `(X₁, X₂, X₃, Y₃) ≠ 0`.

Conclusion: a homogeneous parameter `(s₀ : s₁) ≠ (0 : 0)` with
`s₀² X₂ + s₁² X₁ = 0`, `s₀ L₂ + s₁ L₁ = 0`, `s₀ M₂ + s₁ M₁ = 0`.

In characteristic two this says `(X₁ : X₂) = (s₀² : s₁²)`, `(L₁ : L₂) = (s₀ : s₁)`, and `(M₁ : M₂) = (s₀ : s₁)` whenever the respective pair is nonzero. So the shared-plane coordinates and both polar pairs sit at one common parameter. This is the split condition `g ∧ ℓ^{[2]} = 0` restricted to the shared plane, read as one parameter per label for both sides.

Proof by cases:
* If `(X₁, X₂) ≠ 0`, take `s₀ = √X₁`, `s₁ = √X₂`. The polar relations follow from `X₁L₂² = X₂L₁²` and `X₁M₂² = X₂M₁²` after squaring.
* If `X₁ = X₂ = 0` and `X₃ ≠ 0`, the plus relations force `L₁ = L₂ = 0`. Then take `(s₀, s₁) = (M₁, M₂)`, or `(1, 0)` if both vanish.
* If `X₁ = X₂ = X₃ = 0`, then `Y₃ ≠ 0`. Symmetrically `M₁ = M₂ = 0`, and `(s₀, s₁) = (L₁, L₂)` or `(1, 0)`.

The parameter may be "at infinity" (`s₀ + μ s₁ = 0` for the shift used later), and it need not be distinct across labels. Both issues are handled later: the shift in [CuspQuarticBridgeBuild](CuspQuarticBridgeBuild.md), distinctness in [CuspQuarticOnCurve](CuspQuarticOnCurve.md).

## Other lemmas

* `sq_eq_zero_char_two`: `x² = 0 → x = 0`.
* `kill_basis4`: four linearly independent covectors have no common nonzero kernel vector. It is used with the four diagonal roots `xA, xB, x3, y3` to show `(X₁, X₂, X₃, Y₃) ≠ 0` at each label, since `P.r t ≠ 0`.

[Written proof](../../proofs/common_factor_quartic_intersection.pdf)
