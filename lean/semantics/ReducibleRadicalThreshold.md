# The first support threshold at a reducible radical

`zorn_six_circuit_regular_annihilator_support` starts from a six-label circuit and a regular vector in its annihilator. The annihilator has dimension three. Its support is contained in the twelve surviving labels, and the regular three-space lower bound gives at least twelve. Hence each survivor is active somewhere in the annihilator.

`zorn_reducible_six_circuit_exception_threshold` takes a hyperbolic frame `p,q,z` for this annihilator, with `z` null and polar-orthogonal to the other two basis vectors. These hypotheses describe the reducible norm case. The regular vector `p+q` fixes the term frames and shows that no survivor vanishes on all three basis vectors. The radical purity theorem then supplies the pure-group hypotheses of the polarization theorem.

The number `k` counts labels among the twelve survivors that vanish at `z`. Sylvester's inequality bounds it by the sum of the two opposing nullities. The numerator rank plus each opposing nullity is at most four. With the determinant rank relation and polarization, the arithmetic theorem gives `k ≥ 3`. Therefore the original decomposition has at most nine labels active at `z`, as stated. The arithmetic theorem also gives comparison rank one and numerator rank two when `k = 3`.

`zorn_reducible_six_circuit_exception_bounds` proves the threshold and a strengthening for the case where the support of `p` or `q` lies inside the active support at `z`. Then both opposing kernels of the radical annihilate the same singular pencil. Full contraction vanishes, so the stronger numerator rank bounds force `k ≥ 4`. This is the assertion of activity at most eight in that case. The frame evaluation lemma supplies both the vanishing on the omitted labels and the existence of a nonzero frame evaluation on each survivor.

[Written proof](../../proofs/reducible_six_circuit.pdf)
