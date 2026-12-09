# Assembly of `CuspCore` from the bridge input (`exists_core`)

Module: [CuspQuarticBridgeBuild.lean](../OctonionRank/LowerBound/CuspQuarticBridgeBuild.lean). Over `[Field F] [CharP F 2] [IsAlgClosed F]`. It is the last bridge module. `CuspQuarticFinal` applies it to the decomposition ([CuspQuarticFinal](CuspQuarticFinal.md)).

## Statement

```
theorem BridgeIn.exists_core (B : BridgeIn P) : ∃ D : CuspCore F, D.r = P.r
```

From the bridge input `B` ([CuspQuarticBridgeIn](CuspQuarticBridgeIn.md)) there is abstract cusp data `D` ([CuspQuarticCore](CuspQuarticCore.md)) whose ten columns are exactly the square-root columns of `P`, in the same label order. The equation `D.r = P.r` is what lets `CuspQuarticFinal` transport the normal form of `D.r` back to `(regularTenFlatPairedData h).r`.

## Construction

Take a frame `Fr` (`exists_frame`) and homogeneous parameters `(s₀ t : s₁ t)` (`homog`). Choose `μ ∈ F` outside the finite set `{s₀ t / s₁ t}` (possible since an algebraically closed field is infinite). Then `s₀ t + μ s₁ t ≠ 0` for every label (`hden`; characteristic two turns `−s₀/s₁` into `s₀/s₁`). The fields are:

| field | value |
|---|---|
| `r`, `four` | `P.r`, `P.r_four` |
| `xA`, `xB` | `γ₋a + μ²γ₋ψ₀`, `γ₋ψ₀` (equal to `γ₊(φA + μ²φB)`, `γ₊φB`) |
| `x3`, `y3` | `γ₊ν_{ψ₃}`, `γ₋ψ₃` |
| `lA`, `lB`, `l3` | `ℓ₊(φA + μ²φB)`, `ℓ₊φB`, `ℓ₊ν_{ψ₃}` |
| `mA`, `mB`, `m3` | `ℓ₋(a + μ²ψ₀)`, `ℓ₋ψ₀`, `ℓ₋ψ₃` |
| `c0` | the vector `c` of `hodge_label Fr.hψ₃` |
| `α`, `β` | `1`, `−μ²` |
| `α'`, `β'` | `Fr.α'`, `Fr.β' − Fr.α' μ²` |
| `τ t` | `s₁ t / (s₀ t + μ s₁ t)` |

So `xA, xB` are the shared coordinates of the two diagonal-root spaces (Claim A), `x3` and `y3` are the third plus and minus diagonal roots, and the `ℓ`'s are the polar roots of the corresponding covectors.

## Field proofs

* `par1`, `par2`, `par3`: `homog` plus `par_scalar1`, `par_scalar2`. These are the identities `X₂ + τ²(X₁ + μ²X₂) = 0` and `L₂ + τ(L₁ + μL₂) = 0` for `τ = s₁/(s₀ + μs₁)`. The polar roots of the shifted covector are `ℓ(φA) + μ ℓ(φB)` by `ℓ_semi`, which is why the shift uses `μ²`. The shift moves every label to a finite parameter: the projective parameter `(s₀ : s₁)` becomes the affine `τ`.
* `splitP`, `splitM`: `SideFrame.split` for the pairs `(φA + μ²φB, ν_{ψ₃})` and `(a + μ²ψ₀, ψ₃)`.
* `hodge`: `hodge_label` for `ψ₃` reads `(γ₋a)(γ₋ψ₃) + (γ₊b)(γ₊ν_{ψ₃}) + c0² = 0`. Here `γ₋a = xA − μ² xB = α xA + β xB`, and by `Fr.hq`, `γ₊b = α' γ₋a + β' γ₋ψ₀ = Fr.α' xA + (Fr.β' − Fr.α' μ²) xB`. Hence the stated `α, β, α', β'`.
* `hodge_ne` (`α' ≠ 0 ∨ β' ≠ 0`): otherwise `γ₊b = 0`, contradicting `γ_inj` (`b ⊥ a`, `b ≠ 0`).
* `conicP`, `conicM`: `side_no_conic` ([CuspBridgeConic](CuspBridgeConic.md)) for the plus side with the basis `(φA + μ²φB, φB, ν_{ψ₃})` of `a^⊥`, and for the minus side with `(a + μ²ψ₀, ψ₀, ψ₃)` of `b^⊥`. Their diagonal roots are `(xA, xB, x3)` and `(xA, xB, y3)`. This is the full projected symmetric span on each side.
* `indepM`: `indep4 Fr μ`.
* `indepL`, `indepL'`: `ℓ_indep3` (needs `finrank polarSpan = 3`) for the same two bases.

## What is not built in

`CuspCore` does not require the `τ t` to be distinct or nonzero; distinctness is derived later (`tau_injective`) outside the coincident case. The data `D` may fall in the coincident-scroll case. `CuspQuarticFinal` then needs the separate hypothesis `CuspQuarticNoCoincidentScroll`, discharged by `CuspCore.coincident_false`. Nothing from the diagonal blocks (`RegularDiagonalFrames`) is used anywhere in the bridge.

[Written proof](../../proofs/common_factor_diagonal_obstruction.pdf)
