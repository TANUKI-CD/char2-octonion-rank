# Ingredients of Claim A: kernel vectors, a basis of `b^⊥`, Hodge polar forms

Module: [CuspQuarticBridgeClaimA.lean](../OctonionRank/LowerBound/CuspQuarticBridgeClaimA.lean). Over `[Field F] [CharP F 2] [IsAlgClosed F]`. Claim A itself is stated and proved in [CuspQuarticBridgeClaimA2](CuspQuarticBridgeClaimA2.md). The module docstring summarizes that proof.

## Side-frame lemmas

* `SideFrame.γ_lin3`: `γ` is linear on three-term combinations of covectors annihilating `a`. It extends `γ_lin` of `CuspQuarticBridgeSide`.
* `SideFrame.exists_kernel`: for `a ≠ 0` there is `K ≠ 0` with `γφ · K = 0` for every `φ ⊥ a`. `K` is a nonzero vector killed by the three diagonal-root forms of a basis of `a^⊥`, so it spans the kernel of `g : R → k³`. On the plus side this is `K₊ = ker g₊` and on the minus side `K₋ = ker g₋`. Lean does not assume that `K₊ ≠ K₋`. Claim A's proof shows that `K₊ ∥ K₋` leads to a contradiction.

## Minus covectors

`BridgeIn.exists_two`: there are minus covectors `ψ₁, ψ₂` (annihilating `b`) such that `a, ψ₁, ψ₂` are linearly independent. Since `a ⊥ b`, these form a basis of the 3-dimensional space `b^⊥`. The proof picks two of the three standard basis vectors `perpVec b j₀ _` of `b^⊥`, avoiding one on which `a` has a nonzero coefficient.

## Hodge polar forms

* `Bm ψ = (γ₋a) ∧ (γ₋ψ) + (γ₊b) ∧ (γ₊ν_ψ)`, an alternating matrix on the column space. It is the polar form of the Hodge quadric of `ψ` (`hodge_label` in [CuspQuarticBridgeIn](CuspQuarticBridgeIn.md)). In normalized coordinates these are the forms `B₁ = y₀∧y₁ + x₂∧x₃` and `B₂ = y₀∧y₂ + x₁∧x₃`.
* `Bm_lin`: `Bm` is linear on minus covectors.
* `fm ψ`: the linear functional `N ↦ N(γ₋a, γ₋ψ) + N(γ₊b, γ₊ν_ψ)` on `4 × 4` matrices, i.e. pairing with `Bm ψ`. `Bm_entry` records this: `Bm ψ k l = fm ψ (eₖ ∧ eₗ)`.
* `fm_X`: `fm ψ (X v) = 0` for every `v`, by `hodgeX` and `2 = 0`. So the range `S` of `X` lies in the annihilator of every Hodge polar form.

Claim A shows that the Hodge polar forms `Bm ψ` are dependent.

[Written proof](../../proofs/common_factor_quartic_intersection.pdf), [diagonal obstruction](../../proofs/common_factor_diagonal_obstruction.pdf)
