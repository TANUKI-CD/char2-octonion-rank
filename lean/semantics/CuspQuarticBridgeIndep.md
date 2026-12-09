# The two diagonal-root spaces differ (`y3_not_in_span`)

Module: [CuspQuarticBridgeIndep.lean](../OctonionRank/LowerBound/CuspQuarticBridgeIndep.lean). Over `[Field F] [CharP F 2] [IsAlgClosed F]`, for `B : BridgeIn P` and a frame `Fr : B.Frame` ([CuspQuarticBridgeFrame](CuspQuarticBridgeFrame.md)).

## Helpers

* `bil_symm_alt`: an alternating matrix gives a symmetric bilinear form in characteristic two.
* `bil_span3`: an alternating form that vanishes on the three pairs of a triple `e₀, e₁, e₂` vanishes on `span(e₀, e₁, e₂) × span(e₀, e₁, e₂)`. It also uses `bil M e e = 0`.
* `bilL u v`: `M ↦ bil M u v` as a linear functional.

## Spans

* `plus_in_span`: for every plus covector `φ` (`φ · a = 0`), `γ₊φ ∈ span(γ₋a, γ₋ψ₀, γ₊ν_{ψ₃})`. The plus diagonal-root space `U₊` is spanned by the shared plane and `x3 = γ₊ν_{ψ₃}`, because `φA, φB, ν_{ψ₃}` is a basis of `a^⊥` (`indep3_of_γ` with `indPg`).
* `minus_in_span`: for every minus covector `ψ`, `γ₋ψ ∈ span(γ₋a, γ₋ψ₀, γ₋ψ₃)`. The minus diagonal-root space `U₋` is spanned by the shared plane and `y3 = γ₋ψ₃`.

## `y3_not_in_span`

`∀ d₀ d₁ d₂, γ₋ψ₃ ≠ d₀ γ₋a + d₁ γ₋ψ₀ + d₂ γ₊ν_{ψ₃}`: the minus third root is not in `U₊`. Since both spaces are 3-dimensional and share a plane, this says `U₊ ≠ U₋`. Together with the independence `indPg`, it gives the field `indepM` of `CuspCore` (`xA, xB, x3, y3` independent), proved in `indep4` ([CuspQuarticBridgeFields](CuspQuarticBridgeFields.md)).

Proof. Suppose `y3 ∈ U₊`, so `U₊ = U₋ = span(e₀, e₁, e₂)` with `e₀ = γ₋a`, `e₁ = γ₋ψ₀`, `e₂ = γ₊ν_{ψ₃}`. Let `T : F⁶ → F³` send `v` to the three values `X v (e₀, e₁)`, `X v (e₀, e₂)`, `X v (e₁, e₂)`. For `v ∈ ker T`, `X v` vanishes on `U₊ × U₊` and on `U₋ × U₋` (`bil_span3`), so `v ∈ V_Z` by `mem_VZ` ([CuspQuarticBridgeKer](CuspQuarticBridgeKer.md)). But `dim ker T ≥ 6 − 3 = 3 > 2 ≥ dim V_Z`.

Equivalently, the kernel lines of `g₊` and `g₋` are distinct, since `U₊, U₋` are the images of the transposes. The statement is proved from the incidence alone by the same `V_Z` dimension count as Claim A.

[Written proof](../../proofs/common_factor_diagonal_obstruction.pdf)
