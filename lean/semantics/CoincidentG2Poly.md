# Polynomial tools for the G2 corner

[CoincidentG2Poly.lean](../OctonionRank/LowerBound/CoincidentG2Poly.lean), used by
[CoincidentG2Main](CoincidentG2Main.md). These are univariate facts over a field `F` (Mathlib
`Polynomial`). None is specific to characteristic 2.

* `g2_card_le_natDegree [DecidableEq F] (T : Finset ι) (τ : ι → F)
  (h : ∀ a, #{t ∈ T | τ t = a} ≤ p.rootMultiplicity a) : T.card ≤ p.natDegree`. This is root
  counting with multiplicities along a labelled family: labels sharing a parameter `a` need
  multiplicity at least their number at `a`. The proof uses `card_eq_sum_card_image`, `count_roots`,
  `Multiset.sum_count_eq_card`, and `card_roots'`. For `p = 0` every root multiplicity is `0`, so the
  hypothesis forces `T = ∅`. Hence no `p ≠ 0` hypothesis is needed.
* `g2_fiber_le_mult`: a fiber of size at most 2 is bounded by the multiplicity when `p(a) = 0` whenever
  the fiber is nonempty, and `(X − a)² ∣ p` whenever the fiber has two elements.
* `g2_poly_quotient [IsAlgClosed F] (A B : F[X]) : ∀ n N D, natDegree D = n → D ≠ 0 →
  N² + A N D + B D² = 0 → ∃ k, N = D k ∧ k² + A k + B = 0`. This is integrality of a rational root of
  a monic quadratic. Proof by induction on `deg D`. For a root `e` of `D`, `(X − e) ∣ N²`, so
  `(X − e) ∣ N`. Divide both by `X − e` and cancel `(X − e)²`. When `D` is a nonzero constant, take
  `k = N/D`. Algebraic closure is used only to find a root of a nonconstant `D`.
* `g2_natDegree_le_of_quad`: if `k² + A k + B = 0`, `deg A ≤ n`, and `deg B ≤ 2n`, then `deg k ≤ n`
  (compare `2 deg k` with `max(n + deg k, 2n)`).

[Written proof](../../proofs/common_factor_diagonal_obstruction.pdf)
