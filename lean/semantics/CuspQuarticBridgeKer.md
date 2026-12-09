# The space `V_Z` and the common kernel of the two projected maps

Module: [CuspQuarticBridgeKer.lean](../OctonionRank/LowerBound/CuspQuarticBridgeKer.lean). Over `[Field F] [CharP F 2] [IsAlgClosed F]`, for `B : BridgeIn P` ([CuspQuarticBridgeIn](CuspQuarticBridgeIn.md)). The module docstring also mentions the kernel vectors `K₊, K₋`. Those are constructed in the next module (`exists_kernel` in [CuspQuarticBridgeClaimA](CuspQuarticBridgeClaimA.md)).

## `VZ`

`B.VZ = {v ∈ F⁶ | ∃ u, u · b = 0 ∧ zornAltPlus v = a ∧ u}` as a submodule of the six-space. Here `wedge a u` is the alternating matrix `a uᵀ + u aᵀ` (characteristic two; `RegularTenFlatWedge`). So `VZ` is the set of six-space directions whose plus block is a wedge with the plus common factor `a`, with second factor in `b^⊥`.

* `ker_le_VZ`: `ker (P.XLin) ≤ VZ`. This is exactly the field `hker`.
* `finrank_VZ`: `dim VZ ≤ 2`. Proof: `zornAltPlus` is injective (`zornPlusL_injective`), so `dim VZ = dim zornAltPlus(VZ) ≤ dim {a ∧ u : u ⊥ b}`. The map `u ↦ a ∧ u` on `b^⊥` (dimension 3) has `a` in its kernel (`a ∧ a = 0` in characteristic two, and `a ∈ b^⊥`), so its image has dimension at most 2.
* `zornPlusL`, `wedgeL a`, `dotL b` are the linear-map packagings used in the dimension count.

## `mem_VZ`

Hypotheses on `v`: `X v (γ₊φ, γ₊φ') = 0` for all plus covectors `φ, φ'`, and `X v (γ₋ψ, γ₋ψ') = 0` for all minus covectors `ψ, ψ'`. Conclusion: `v ∈ VZ`.

Meaning: if `X v` vanishes on both diagonal-root spaces, `v` lies in the common kernel of the two projected alternating maps `Λ²g₊ ∘ X` and `Λ²g₋ ∘ X`, and this common kernel lies in `V_Z`. Proof:
* By `xP`, the plus block `zornAltPlus v` vanishes on `a^⊥ × a^⊥`, hence `zornAltPlus v = a ∧ u` (`starVanish_iff`).
* By `xM` and `zornAltMinus = hodgeAlt ∘ zornAltPlus`, the Hodge dual vanishes on `b^⊥ × b^⊥`, hence `zornAltPlus v` kills `b` (`mulVec_eq_zero_of_hodge_star`).
* `(a ∧ u) b = (u·b) a + (a·b) u = (u·b) a`, and `a · b = 0`, so `u · b = 0`.

The module proves the inclusion into `V_Z` and `dim V_Z ≤ 2`. The equality with `ker X` is obtained inside the proof of Claim A, under the hypothesis being refuted ([CuspQuarticBridgeClaimA2](CuspQuarticBridgeClaimA2.md)).

[Written proof](../../proofs/common_factor_quartic_intersection.pdf)
