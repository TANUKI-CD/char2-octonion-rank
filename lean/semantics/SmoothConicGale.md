# Gale identities for the twelve local summands

[Factorization and derivative](../OctonionRank/LowerBound/SmoothConicGale.lean), [row dimensions](../OctonionRank/LowerBound/SmoothConicGaleRanks.lean), [abstract row-rank lemma](../OctonionRank/LowerBound/GaleDimensions.lean)

The term space is indexed by the subtype $L$ of original labels outside the six common erasures. The linear map $B$ evaluates the second forms of those terms and $C$ sends a vector of term coefficients to the corresponding linear combination of output columns. The diagonal map at a first input uses the literal values of the original first forms. The explicit factorization is $C D(x) B=L_x$. At the radical input this composition is invertible, giving injectivity of $B$ and surjectivity of $C$.

The cut $A$ consists exactly of local labels erased by the given conic point. The map $J$ extends a coefficient tuple on $A$ by zero and $P$ restricts coefficients to $A$. The derivative diagonal on $A$ has the actual values at the radical vector, all nonzero. Both the slice kernel and $\ker C$ have dimension four. `zorn_simple_conic_root_gale_image` uses the derivative image theorem to identify $P(\ker C)$ with the diagonal scaling of $J^{-1}(\operatorname{im}B)$.

An output Gale row evaluates one labeled coefficient on $\ker C$. An input Gale row evaluates a linear form annihilating $\operatorname{im}B$ on the coordinate basis vector for that same label. The span of the output rows on $A$ has dimension $\dim P(\ker C)$. The span of the input rows on $A$ has dimension equal to the rank of restriction of the annihilator along $J$. This is the codimension of $J^{-1}(\operatorname{im}B)$. The resulting sum is exactly $|A|$. These dimensions record the actual restricted row spaces, including dependencies between rows.

The nonzero-row calculation excludes an essential column or a coordinate vector in the image of $B$ by using the three slices in the spin frame. A singleton erasure contradicts the exact rank sum because each side contributes a nonzero row. With the stated exclusions for activity five through seven, positive root degrees consequently belong to $\{2,3,4,8\}$.

[Written proof](../../proofs/smooth_six_circuit_two_short_roots.pdf)
