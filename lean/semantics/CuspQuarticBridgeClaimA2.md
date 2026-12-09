# Claim A (`BridgeIn.claimA`)

Module: [CuspQuarticBridgeClaimA2.lean](../OctonionRank/LowerBound/CuspQuarticBridgeClaimA2.lean). Over `[Field F] [CharP F 2] [IsAlgClosed F]`, for `B : BridgeIn P` ([CuspQuarticBridgeIn](CuspQuarticBridgeIn.md)). Definitions `Bm`, `fm`, `exists_kernel`, `exists_two` are from [CuspQuarticBridgeClaimA](CuspQuarticBridgeClaimA.md). `VZ`, `finrank_VZ`, and `mem_VZ` are from [CuspQuarticBridgeKer](CuspQuarticBridgeKer.md).

## Statement

```
theorem claimA : ∃ ψ₀ : Vec 4 F, dot ψ₀ B.b = 0 ∧
    (∀ c₀ c₁ : F, c₀ • B.a + c₁ • ψ₀ = 0 → c₀ = 0 ∧ c₁ = 0) ∧ B.Bm ψ₀ = 0
```

There is a minus covector `ψ₀` (`ψ₀ · b = 0`), linearly independent of `a`, whose Hodge polar form vanishes:
`(γ₋a) ∧ (γ₋ψ₀) = (γ₊b) ∧ (γ₊ν_{ψ₀})` (equality and vanishing of the sum coincide in characteristic two). Since `ψ ↦ Bm ψ` is linear and `Bm a` involves `γ₋a ∧ γ₋a = 0` and `ν_a = cross3 w a a = 0`, the statement is equivalent to: the Hodge polar forms of a basis `ψ₁, ψ₂` of `b^⊥ / a` are linearly dependent.

Consequence ([CuspQuarticBridgeFrame](CuspQuarticBridgeFrame.md)): the plane `span(γ₋a, γ₋ψ₀)` in the minus diagonal-root space equals the plane `span(γ₊b, γ₊ν_{ψ₀})` in the plus diagonal-root space. This shared plane is what makes the two sides have common coordinates `xA, xB` in `CuspCore`.

## Proof

Take `ψ₁, ψ₂` from `exists_two`. If `l Bm ψ₁ + m Bm ψ₂ = 0` with `(l, m) ≠ 0`, then `ψ₀ = l ψ₁ + m ψ₂` works. Otherwise assume the two forms are independent:
1. The functionals `fm ψ₁, fm ψ₂` restricted to alternating matrices are independent, so `Gr = (fm ψ₁, fm ψ₂)` maps the 6-dimensional space of alternating matrices onto `F²`, and `dim ker Gr = 4`.
2. `range X ≤ ker Gr` (`fm_X`) and `ker X ≤ VZ` with `dim VZ ≤ 2`. Rank-nullity on the 6-dimensional six-space then forces `range X = ker Gr` (dimension 4) and `ker X = VZ` (dimension 2).
3. `kill`: an alternating `N` killed by `fm ψ₁`, `fm ψ₂` and vanishing on both diagonal-root spaces is zero. Indeed `N = X v` by step 2, then `v ∈ VZ = ker X` by `mem_VZ`, so `N = 0`.
4. With `K₊, K₋` from `exists_kernel`, `N = K₊ ∧ K₋` satisfies all hypotheses of `kill` (`bil_wedge_kill`: a wedge with a common kernel vector vanishes on pairs killed by it). Hence `K₊ ∧ K₋ = 0`, so `K₋ = c K₊` with `c ≠ 0`.
5. Then `K₊` is killed by both diagonal-root spaces, and for any `m` independent of `K₊`, `N = K₊ ∧ m` again satisfies the hypotheses of `kill` (`fmK`). So `K₊ ∧ m = 0`, which contradicts the independence of `K₊` and `m`.

[Written proof](../../proofs/common_factor_quartic_intersection.pdf) · [Written proof](../../proofs/common_factor_diagonal_obstruction.pdf)
