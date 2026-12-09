# The companion operator after one short root

[Lean source](../OctonionRank/LowerBound/SpinCompanion.lean)

For a fixed copy endomorphism $X$, the radical block map sends $(u,v)$ to $(Xu+v,u)$. In characteristic two its inverse sends $(u,v)$ to $(v,u+Xv)$. The opposite block map sends $(u,v)$ to $(Yu,v)$. Their composition in the order opposite times inverse radical gives $(Yv,u+Xv)$.

The eight complementary terms factor the two block maps through the same two opposing coefficient maps and two diagonals of actual weights. Since the radical block map is invertible and all three intervening spaces have dimension eight, the output coefficient map is a linear equivalence. Each radical weight is nonzero. The ratio of the opposite weight to the radical weight is the corresponding diagonal entry of the companion operator in that output basis.

When $X,Y$ are diagonal in a common four-copy basis, a companion eigenvector at $t$ is specified by its second spin component. Each coordinate of that component is arbitrary exactly when its quadratic $t^2+x_i t+y_i$ vanishes. The eigenspace dimension is therefore the number of these quadratic zeros. The generic diagonal-eigenspace result also counts the dimension by the ratio entries in the complementary-term basis.

[Written proof](../../proofs/smooth_six_circuit_two_short_roots.pdf)
