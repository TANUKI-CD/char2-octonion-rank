# Kernel multiplicities of polynomial matrices

Module `OctonionRank.LowerBound.PolyMatMult`. These are general facts about square matrices over `F[X]` for any field `F`. They show that a point where `B(w)` has a `k`-dimensional kernel is a root of `det B` of multiplicity at least `k`, and use this to bound the number of kernel points. The PairedQuadric modules use this bound for their root count.

Throughout, `B.map (Polynomial.eval w)` is the constant matrix `B(w)` obtained by evaluating every entry at `w`. `mulVec` is ordinary matrix-vector multiplication. So `(B.map (eval w)).mulVec v = 0` says that `v` lies in the kernel of `B(w)`. Divisibility by `(X - C w) ^ k` is the Lean form of "`w` is a root of multiplicity at least `k`".

## Column divisibility

`pow_sum_dvd_det_of_column_dvd` says that if every entry in column `j` is divisible by `p ^ m j`, then `p ^ (∑ j, m j)` divides the determinant. The proof uses the Leibniz expansion: each term contains exactly one entry from each column. This is the divisibility form of `polynomial_det_order_ge_column_orders` in `PolynomialMatrixOrder`, for an arbitrary polynomial `p` rather than `X`.

## Multiplicity from a kernel subspace

`pow_finrank_dvd_det_of_le_ker` takes a subspace `W` of `F^n` contained in the kernel of `B(w)`, written as `LinearMap.ker (B.map (eval w)).mulVecLin`. It concludes `(X - C w) ^ finrank W ∣ det B`. The proof picks a basis of `F^n` in which `finrank W` vectors lie in `W`, using `exists_basis_with_two_subspace_flags` with both subspaces equal to `W`. Let `Q` be the constant invertible matrix with these basis vectors as columns. A column of `B * Q` that comes from `W` vanishes at `w`, so each of its entries is divisible by `X - C w`. The column bound gives `(X - C w) ^ finrank W ∣ det B * det Q`. Since `det Q` is a nonzero constant, it is a unit and can be cancelled.

`pow_card_dvd_det_of_ker` is the same statement for a linearly independent family `v : ι → F^n` indexed by any finite type, all of whose members are in the kernel of `B(w)`. The exponent is `Fintype.card ι`, because the span has that dimension.

`pow_dvd_det_of_ker` is the case `ι = Fin k`:
`(B : Matrix (Fin n) (Fin n) F[X]) (w : F) (v : Fin k → (Fin n → F)) (hv : LinearIndependent F v) (hk : ∀ i, (B.map (eval w)).mulVec (v i) = 0) : (X - C w) ^ k ∣ B.det`.
No nondegeneracy hypothesis is needed. If `det B = 0`, the conclusion holds trivially. Linear independence forces `k ≤ n`.

## Counting kernel points

`card_le_natDegree_det_of_fin` works with any size `n`. `card_le_natDegree_det` is the case `n = 4`. The data are `m` labelled kernel points. Label `t` has a value `z t ∈ F` and a vector `u t ∈ F^n` with `B(z t) u t = 0`. The hypotheses are:
- `hB : B.det ≠ 0`. This is needed because `natDegree 0 = 0` in Lean.
- `hind`: for every set `S` of at most `n` labels, the vectors `u t` with `t ∈ S` are linearly independent, as a family indexed by the subtype of `S`. In particular, distinct labels have non-proportional vectors. It is a condition on labels, not on the set of vectors, so repeated labels with the same vector are excluded by `hind` rather than collapsed.
- `hnz`: `B(w) ≠ 0` for every `w ∈ F`.

The conclusion is `m ≤ natDegree (det B)`. Labels with equal values `z t` may occur, and each label counts once.

Proof. Group the labels by value: `S w` is the set of `t` with `z t = w`. Suppose `S w` had at least `n` labels. Then `n` of them would give `n` independent vectors in the kernel of `B(w)`. The kernel would be all of `F^n`, so `B(w) = 0`, contradicting `hnz`. Hence `|S w| < n`, the labels in `S w` are independent by `hind`, and `(X - C w) ^ |S w|` divides `det B` by `pow_card_dvd_det_of_ker`. For distinct values these powers are pairwise coprime (`pairwise_coprime_X_sub_C`, `IsCoprime.pow`). Their product over the distinct values divides `det B` (`Finset.prod_dvd_of_coprime`). The product has degree `∑ |S w| = m`. Since `det B ≠ 0`, `natDegree_le_of_dvd` gives the bound.

The Lean proof in fact shows `|S w| ≤ n - 1` for each value, which is 3 when `n = 4`. The bound `m ≤ natDegree (det B)` is the only conclusion exported.

[Written proof](../../proofs/smooth_polar_pair_exclusion.pdf)
