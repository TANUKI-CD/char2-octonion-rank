# Applying the root graph to the smooth conic

[SmoothConicFrame.lean](../OctonionRank/LowerBound/SmoothConicFrame.lean) works in a frame (p,q,z) where (p,q) are null and paired to one, and (z) is orthogonal to both and has norm one. It proves the formulas for the norm and polar form in that frame. `zornConicParameter` indexes the representative at infinity by `none` and a finite representative by `some t`, with vector (t^2p+q+tz). Each representative is nonzero and null. Distinct parameters pair nontrivially, and the third frame vector is orthogonal to every representative.

[SmoothConicRootData.lean](../OctonionRank/LowerBound/SmoothConicRootData.lean) ties the finite graph to the actual length-eighteen decomposition. The twelve local labels are the subtype of positions outside the six labels (E) that vanish on the frame. The zero set `conicZeroLabels` is obtained by testing the first coefficient of each of those actual local labels at a given conic parameter. The theorem assumes the stated root multiplicities and incidence constraints on a finite injective family of parameters. It proves disjointness of the actual short supports by the rank-eight bound on every two-dimensional restriction.

The incidence theorem supplies two short points and an eight-active point on the conic where their four common zero labels are active. Their local labels are carried back into the original eighteen positions. Scaling one short representative normalizes its polar pairing with the other and preserves every active label. The original third frame vector remains orthogonal to both and still has norm one. `zorn_smooth_six_support_contradiction` then gives the contradiction under the supplied five-label independence and null activity exclusions.

The local root sets, allowed degrees, and adjacency constraints are derived in [SmoothCircuitReduction.lean](../OctonionRank/LowerBound/SmoothCircuitReduction.lean) under the earlier circuit and activity exclusions. The low-degree case and the one-short and three-short configurations require the separate existence proof for a degree-four vertex.

[Written proof](../../proofs/smooth_six_circuit_two_short_roots.pdf)
