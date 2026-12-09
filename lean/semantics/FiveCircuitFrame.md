# The frame of a five-label dependence

[Lean source](../OctonionRank/LowerBound/FiveCircuitFrame.lean)

`FiveFrame d E u v` packages: `|E| = 5`, `dim W = 4` for `W = labelKernel d.a E`, `subspaceSupport d.a W = univ \ E`, null `u, v ∈ W` with `B(u,v) = 1`, the radical `R = pairOrthogonal W u v` of dimension two orthogonal to `W`. `five_frame_exists` produces it from `ZornNoThirteenLabelSingularFour` for any dependent five-label set. `swap` exchanges `u` and `v`. `decomp`, `polar_eq` give the coordinates `w = r + B(v,w) u + B(u,w) v`; `norm_eq` gives `N(w) = B(v,w) B(u,w)` when `R` is totally singular (so `N|_W = ab` with `a = B(v,·)`, `b = B(u,·)`).

[Written proof](../../proofs/five_circuit_compression.pdf) · [Written proof](../../proofs/twelve_singular_and_four_circuits.pdf)
