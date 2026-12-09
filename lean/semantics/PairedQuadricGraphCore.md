# The graph lemma for split equations of bidegrees (3,1) and (1,3)

Modules `PairedQuadricHomEval` and `PairedQuadricGraphCore`.
[Lean source (HomEval)](../OctonionRank/LowerBound/PairedQuadricHomEval.lean),
[Lean source (GraphCore)](../OctonionRank/LowerBound/PairedQuadricGraphCore.lean)

These two modules are pure polynomial algebra over a field. They control the common zeros of the
two split equations on `ℙ¹ × ℙ¹` by a resultant along a graph.

## Homogeneous evaluation (`PairedQuadricHomEval`)

`homEval n P a b = Σ_{k ≤ n} P_k a^{n-k} b^k` is the binary form of formal degree `n` attached to
`P`, evaluated at a pair of polynomials; `homEvalF` is the same at a pair of scalars. So
`homEvalF n P a b = aⁿ P(b/a)` for `a ≠ 0` (`homEvalF_of_ne`) and `P_n bⁿ` for `a = 0`
(`homEvalF_zero_left`).

* `homEvalF_mul`, `homEval_mul`: multiplicativity for formal degrees `m + n`.
* `natDegree_homEval_le`, `coeff_homEval`: degree bound `n d` and top coefficient.
* `homEvalF_common_zero`: coprime `P, Q` of formal degree `n`, one of them of exact degree `n`,
  have no common zero `(a : b) ≠ 0` of their binary forms, including the point at infinity.

## The graph lemma (`PairedQuadricGraphCore`)

```lean
theorem graph_core [CharP F 2] [IsAlgClosed F] {Φ₀ Φ₁ Ψ₀ Ψ₁ : F[X]}
    (deg ≤ 3 for all four) (hC₂ : Φ₀.coeff 3 ≠ 0 ∨ Φ₁.coeff 3 ≠ 0)
    (hC₃ : Ψ₀.coeff 3 ≠ 0 ∨ Ψ₁.coeff 3 ≠ 0) (x y : Fin 10 → F)
    (hf : ∀ t, Φ₀(x t) + y t * Φ₁(x t) = 0)
    (hg : ∀ t, Ψ₀(y t) + x t * Ψ₁(y t) = 0)
    (hdist : distinct points) (hV : ≤ 2 points on each line x = c)
    (hH : ≤ 2 points on each line y = c)
    (hPl : ≤ 3 points on each nonzero a + b x + c y + d x y = 0) :
    IsCoprime Φ₀ Φ₁ ∧ Function.Injective x
```

Meaning. In the affine chart `p = (1, x)`, `q = (1, y)` of `ℙ¹ × ℙ¹`, the `(3,1)` form is
`F = Φ₀(x) + y Φ₁(x)` and the `(1,3)` form is `G = Ψ₀(y) + x Ψ₁(y)`. The ten nodes `(x_t, y_t)` are
common zeros. `hC₂, hC₃` say that `F` (resp. `G`) has no component on the line at infinity of its
cubic variable. `hV, hH, hPl` are the incidence bounds coming from "any four columns are
independent": at most two nodes on a ruling and at most three on a hyperplane section of the Segre
quadric (the bilinear equations `a + bx + cy + dxy = 0`). Conclusion: `Φ₀, Φ₁` are coprime (so
`F` has no vertical component and no common factor) and the ten first coordinates are distinct.

Proof.
1. `gcd_factor_data`: write `Φᵢ = h Aᵢ` with `h = gcd`, `A₀, A₁` coprime, with degree and top
   coefficient bookkeeping.
2. Nodes with `h(x_t) = 0` number at most `2 deg h` (`card_le_two_mul_roots` with `hV`). The other
   nodes lie on the graph `y = A₀(x)/A₁(x)`, on which `x` is injective.
3. `R = homEval 3 Ψ₀ A₁ A₀ + X · homEval 3 Ψ₁ A₁ A₀` is `G` restricted to the graph, cleared by
   `A₁³`. It has degree at most `1 + 3(3 - deg h)` and vanishes at the graph nodes.
4. If `R ≠ 0`: `10 ≤ 2 deg h + 1 + 3(3 - deg h) = 10 - deg h`, so `deg h = 0`. Hence coprimality
   and injectivity.
5. If `R = 0` and `deg h ≤ 1`: factor `Ψ` by its gcd `γ`; `homEval γ A₁ A₀ ≠ 0`
   (`homEval_ne_zero_of_coprime`), so the reduced restriction vanishes, `Ah = X Bh`. The reduced
   `Ψ` have no common zero (`homEvalF_common_zero`, using `hC₃`), so `Bh` has no root and is
   constant. Comparing coefficients of degree `(3 - deg γ)(3 - deg h)` then produces a common zero
   of the reduced `Ψ` at the pair of top coefficients of `A₁, A₀`, which is nonzero by `hC₂`. This
   is the case "`G` contains the graph of `F`".
6. If `R = 0` and `deg h ≥ 2`: the graph is a horizontal line (at most 2 nodes) or a bilinear curve
   (at most 3 nodes), and with step 2 the count is at most `6 + 2` or `4 + 3`, fewer than ten.

[Written proof](../../proofs/regular_pencil_paired_quadrics.pdf)
