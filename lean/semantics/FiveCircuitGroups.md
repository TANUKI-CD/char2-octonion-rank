# The group bound on the radical

[Lean source](../OctonionRank/LowerBound/FiveCircuitGroups.lean)

A group is the set of core labels vanishing at a nonzero `x ∈ R`. `pair_shares`: two labels of a group have a common kernel in `W` that is a totally singular pencil (polar zero since `x` is radical, singular by the tangent bound, as at most eleven labels survive) hence lies in `T_u` or `T_v`, so they cut the same plane out of that half. `not_both_planes`: two distinct labels cannot share the planes of both halves (their kernels in `W` would coincide; twelve-label bound). `group_le_three`: all members of a group share the plane of one half, which the exceptional label of that half also kills; the pencil bound gives at most four members, and four would leave exactly seven active labels at `x`. `exists_small_group`: eleven core labels partitioned into groups of size at most three force a group of size at most two (fiber counting over the map `t ↦` group of `t`). This is Lemma `lem:groups` of `proofs/five_circuit_compression.tex`.

[Written proof](../../proofs/five_circuit_compression.pdf)
