# Products of a five-circuit annihilator with a pencil kernel

[Lean source](../OctonionRank/LowerBound/FivePencilProducts.lean)

This is the linear-algebra core of the nonsingular-radical branch of `cor:five`; see FivePencilExclusion.md. Throughout, `W = labelKernel d.a E` is the annihilator of a dependent five-label set `E`, packaged in a `FiveFrame d E u v`: `dim W = 4`, null `u, v ∈ W` with `B(u,v) = 1`, and the radical `R = pairOrthogonal W u v` of dimension two, orthogonal to `W`. Here `B = zornPolar` and `N = zornNorm`.

* `zorn_polar_products`: `B(xy, x'y') + B(xy', x'y) = B(x,x') B(y,y')` for all coordinate vectors. This is the composition law `N(xy) = N(x)N(y)` polarized in both arguments. It is checked by `ring` on the coordinate formulas.
* `fivePencil_finrank_map_add_inf_ker`: rank-nullity for `f` restricted to a subspace `N`: `dim f(N) + dim (N ∩ ker f) = dim N`.
* `fivePencil_exists_independent_pair`: a two-dimensional subspace contains `y₁, y₂` with `α y₁ + β y₂ = 0 ⇒ α = β = 0`.
* `fivePencil_pair_orthogonal`: suppose every `p ∈ P` satisfies `p y₁ = p y₂ = 0` (left multiplication), `y₁, y₂` are independent, and `u' y₁ + v' y₂ = 0`. Then `B(u', p) = B(v', p) = 0` for all `p ∈ P`. Proof: by the identity with `p y_k = 0`, `B(u' y₁, p w) = B(u',p) B(y₁,w)` for every `w`. Hence `B(B(u',p) y₁ + B(v',p) y₂, w) = B(u'y₁ + v'y₂, pw) = 0` for every `w`, and nondegeneracy and independence give the claim. No hypothesis on `P` other than the two vanishing products is used.
* `fivePencilPerp P`: the polar orthogonal `{x | ∀ p ∈ P, B(x,p) = 0}`.
* `FiveFrame.perp_pencil_decomp`: let `r ∈ R` with `N(r) ≠ 0`, and let `P ≤ W` be two-dimensional and totally singular. Every `w ∈ W ∩ P^⊥` has the form `p + α r` with `p ∈ P`. Proof: `P ⊕ F r ⊆ W ∩ P^⊥` has dimension three (`r ∉ P` since `N(r) ≠ 0`). If `W ⊆ P^⊥`, then `P ⊆ R` (since `u, v ∈ W`), so `P = R` by dimension and `r ∈ P`, which is impossible. Hence `W ∩ P^⊥` is a proper subspace of the four-space `W`, and the two spaces agree by dimension.
* `FiveFrame.pencil_products_cancel`: with these hypotheses and `y₁, y₂` as above, `u', v' ∈ W` and `u' y₁ + v' y₂ = 0` imply `u', v' ∈ P`. By the two previous items, `u' = p + α r` and `v' = p' + β r`. Then `r(α y₁ + β y₂) = 0`, and `r̄ (r y) = N(r) y` (`zorn_conjugate_left`) gives `α y₁ + β y₂ = 0`, so `α = β = 0`.
* `FiveFrame.pencil_products_finrank`: `dim (W y₁ + W y₂) = 4`, written as `finrank (W.map (zornRight y₁) ⊔ W.map (zornRight y₂)) = 4`. Each `W y_k` has dimension `4 - 2`, because the kernel of `x ↦ x y_k` on `W` is exactly `P`. The two images meet only in `0` by the cancellation lemma.

The hypotheses that make the cancellation work are exactly the nonsingular radical (`N(r) ≠ 0`) and the polar rank two of `W` (built into `FiveFrame`). For a singular radical, `W ∩ P^⊥` can contain a totally singular three-space, and the count fails. That branch is handled separately by `five_frame_singular_radical_impossible`.

[Written proof](../../proofs/twelve_singular_and_four_circuits.pdf)
