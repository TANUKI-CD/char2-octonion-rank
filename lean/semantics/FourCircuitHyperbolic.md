# Quadratic geometry of the circuit annihilator

[FourCircuitHyperbolic.lean](../OctonionRank/LowerBound/FourCircuitHyperbolic.lean) proves statements about a subspace `W` of dimension five and a subspace `R ≤ W` of dimension three that is polar-orthogonal to all of `W` (`∀ r ∈ R, ∀ w ∈ W, zornPolar r w = 0`). For a four-label circuit these are the annihilator and the polar radical. Only these hypotheses are used. The characteristic is two.

* `four_circuit_polar_zero_of_sup_le`: a subspace `K ≤ W` with `dim (K ⊔ R) ≤ 4` is polar-zero. In particular, a four-space containing `R`, or a three-space meeting `R` in a plane, has polar rank zero. The proof: `K ⊔ R` is `R` plus at most one more line, and the polar form is alternating.
* `four_circuit_exists_polar_pair_of_sup`, `four_circuit_exists_null_pair_of_sup`, `four_circuit_exists_nonnull_of_sup`: if `V ≤ W` and `dim (V ⊔ R) ≥ 5`, then `V` contains two vectors with nonzero polar pairing, a hyperbolic null pair, and a nonnull vector. A polar-zero `V` would make the five-dimensional `V ⊔ R` polar-zero. In other words, `V` surjects onto the regular polar quotient.
* `four_circuit_sup_pair_finrank` and `four_circuit_functional_vanishes_of_pair`: for `P ≤ R` and a hyperbolic pair `p, q` of `W`, the sum `P ⊔ ⟨p⟩ ⊔ ⟨q⟩` has dimension `dim P + 2`. Hence a covector vanishing on `P`, `p`, and `q` vanishes on every subspace of dimension `dim P + 2` containing them.
* `four_circuit_three_nulls_some_orthogonal`: if `R` is totally singular, three null vectors of `W` cannot have pairwise nonzero polar pairings. The proof writes the third as `r + a e₁ + b e₂`, so its norm is `ab·B(e₁,e₂)`. This is the statement that the null cone of the hyperbolic plane `W/R` is two lines.
* `four_circuit_null_radical_exists` (algebraically closed): if some `c₀ ∈ R` is nonnull, the null vectors of `R` form a two-dimensional subspace `R₀`. Since `N` is additive on `R` in characteristic two, `R = R₀ ⊕ ⟨c₀⟩` by a square root. Equivalently, `R₀ = ker ν` with `N|_R = ν²`.
* `four_circuit_nonnull_opposing_kernels_trivial`: at a nonnull first input `w`, any label set containing `activeLabels d w` has trivial annihilators in the second and output modes, because left multiplication by `w` is bijective.

[Written proof](../../proofs/twelve_singular_and_four_circuits.pdf)
