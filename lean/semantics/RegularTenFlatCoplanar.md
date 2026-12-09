# The coplanar case

Module: [RegularTenFlatCoplanar.lean](../OctonionRank/LowerBound/RegularTenFlatCoplanar.lean).
Used by Part A ([RegularTenFlatIndependent.md](RegularTenFlatIndependent.md)) and Part B
([RegularTenFlatPolarClass.md](RegularTenFlatPolarClass.md)).

## Statements

* `not_pairIndependent_iff_polarPart`: for `u ≠ 0`, the pair `(u, v)` is dependent iff
  `polarPart (u vᵀ) = 0`. So "nonsquare" (`PairIndependent`) and "nonzero polar part" agree
  once the first factor is nonzero.
* `exists_pairIndependent_right`: every nonzero `l` has a partner `m` independent of it.
* `RegularSide.square_card_le_three`: let the dyads be dependent and the factors nonzero. Then
  at most three labels are square. Four squares would make every label square
  (`all_square_of_four`), which `not_all_square` excludes. See
  [RegularTenFlatDims.md](RegularTenFlatDims.md).
* `RegularSide.coplanar_false_of_card`: the main statement, below.
* `RegularSide.coplanar_false`: the same with the count supplied by `square_card_le_three`, for
  dependent dyads.

For `coplanar_false_of_card`, suppose:
* all first factors are nonzero;
* at most three labels are square;
* there is a nonzero covector `l` with `l·x_t = l·y_t = 0` for every nonsquare label `t`.

Then we get `False`. Geometrically, all nonsquare factor planes lie in the hyperplane `ker l`.

Proof. The at most three square first factors span less than `F⁴`. Take `μ ≠ 0` orthogonal to
them. Since `y_t ∥ x_t` at square labels, `μ` also kills the square second factors.
* If `l, μ` are independent, `(l, μ)` is a cross pair. At nonsquare labels `l·x_t = 0`, and at
  square labels `μ·y_t = 0`.
* If `μ = c l`, then `l` kills every first factor, and `(l, m)` is a cross pair for any
  independent `m`.

Both contradict `cross_pair_false` (see [RegularTenFlatPlanes.md](RegularTenFlatPlanes.md)).

[Written proof](../../proofs/six_label_independence_and_maximal_flats.pdf)
