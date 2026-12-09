# Pairwise meeting planes

Module: [RegularTenFlatMeeting.lean](../OctonionRank/LowerBound/RegularTenFlatMeeting.lean). This
is pure linear algebra in `F⁴`. It is used in Part A
([RegularTenFlatIndependent.md](RegularTenFlatIndependent.md)) and Part B
([RegularTenFlatPolarClass.md](RegularTenFlatPolarClass.md)).

## Statements

* `finrank_vec4` and `exists_ne_zero_mem_of_ne_bot` are helpers.
* `planes_inf_eq_span`: two distinct two-dimensional subspaces `P ≠ Q` with a common nonzero
  vector `a` satisfy `P ⊓ Q = span{a}`.
* `planes_concurrent_or_coplanar`: the main statement, below.

For `planes_concurrent_or_coplanar`, take a family `P : ι → Submodule F (Vec 4 F)`, a finite
index set `S`, and suppose:
* `finrank (P i) = 2` for `i ∈ S`;
* `P i ⊓ P j ≠ ⊥` for all `i, j ∈ S`.

Then one of the following holds:
* some nonzero `a` lies in every `P i` with `i ∈ S` (concurrent);
* some subspace `H` with `finrank H ≤ 3` contains every `P i` with `i ∈ S` (coplanar).

The degenerate cases are included. If all planes are equal, or `S` is empty, the first
alternative holds. For empty `S` the witness is `e₀`.

Proof. Take two distinct planes `P₁, P₂` with common line `ka`, and put `H = P₁ + P₂`. Then
`dim H = 3`. Every other plane `P` either contains `a`, or meets `P₁` and `P₂` in two independent
vectors and so lies in `H`. A plane `P_i ∌ a` inside `H` and a plane `P_j ⊄ H` through `a` cannot
coexist. `P_j ⊓ H` is the line `ka`, while `P_i ⊓ P_j` is a nonzero vector of `P_j ⊓ H`, which
would force `a ∈ P_i`.

## Written source and use

The source is the proof of `thm:regular` in
[maximal_flat_polar_obstructions.tex](../../proofs/maximal_flat_polar_obstructions.pdf): "A
decomposable linear space of bivectors in dimension four either has a common factor or lies in a
three-space. ... take two distinct support planes. They meet in a line and span a three-space. A
third plane either contains that line or lies in the three-space, as it meets both in lines." The
Lean lemma is stated for an arbitrary family of planes, not for bivectors. Callers apply it to the
factor planes `span{x_t, y_t}` of the nonsquare labels, when no two of those planes are
complementary. Planes meet exactly when their polar parts have zero mutual wedge. The callers then
use the coplanar exclusion ([RegularTenFlatCoplanar.md](RegularTenFlatCoplanar.md)) and the
concurrent exclusion ([RegularTenFlatConcurrent.md](RegularTenFlatConcurrent.md)), or, in Part B,
the common-factor conclusion.
