# Fixed vectors of a Frobenius-twisted map

Module: [RegularTenFlatSemilinear.lean](../OctonionRank/LowerBound/RegularTenFlatSemilinear.lean).
This module provides the counting tool for the concurrent full-rank case of Part A (see
[RegularTenFlatConcurrentCount.md](RegularTenFlatConcurrentCount.md)).

## Statements

* `vsq v` is the coordinatewise square `(vᵢ²)ᵢ` on `Fin n → F`. It is the Frobenius `v^[2]`.
* `vsq_sum_smul`: in characteristic two, `(∑ c_k b_k)^[2] = ∑ c_k² b_k^[2]`. This is Frobenius
  semilinearity.
* `vsq_eq_zero` and `vsq_smul` are helpers.
* `exists_dot_orthogonal_vec` is the `Fⁿ` version of `exists_dot_orthogonal`.
* `vsq_linearIndependent`: over an algebraically closed field of characteristic two, the
  squares of independent vectors are independent. A relation `∑ d_k b_k^[2] = 0` is the square
  of `∑ √d_k b_k = 0`.
* `frobenius_fixed_binary`: the main statement, below.

For `frobenius_fixed_binary`, let `G` be a `3 × 3` matrix and `b₀, b₁, b₂` independent vectors
with `G b_k = b_k^[2]`. Let `f` satisfy `G f = f^[2]`. Then `f = ∑ c_k b_k` with every
`c_k ∈ {0, 1}`.

Proof. Write `f = ∑ c_k b_k`. Then `G f = ∑ c_k b_k^[2]` and `f^[2] = ∑ c_k² b_k^[2]`. By
independence of the `b_k^[2]`, `c_k = c_k²`.

## Meaning

The solutions of `G f = f^[2]` are the fixed points of the semilinear map `f ↦ √(G f)`. When
three independent fixed vectors exist, the fixed vectors form the `F₂`-span of that basis. So at
most `2³ - 1 = 7` nonzero fixed vectors occur. The theorem does not assume `G` invertible. It
only needs a basis of fixed vectors, and the caller produces that basis from three labels.

The lemma is used in the concurrent case of `RegularSide.dyad_linearIndependent`; see
[RegularTenFlatIndependent.md](RegularTenFlatIndependent.md).

[Written proof](../../proofs/six_label_independence_and_maximal_flats.pdf)
