# Ordinary rank on a totally singular three-space

[SingularThree.lean](../OctonionRank/LowerBound/SingularThree.lean) starts with the restriction to the columns (e_0,e_1,e_2) of the Zorn basis. It splits the second input into a three-dimensional scalar pairing block and another block parametrized by ((y,s)) with (y\in F^3) and (s\in F). The unused lower coordinate is zero in these tests.

The scalar input block produces only the output at coordinate zero, where the value is the dot product with the first input. This forces the second-input coefficients to separate the scalar block. The first use of `block_substitution_graph` removes three actual labels. The output changes only at coordinate zero. The retained ((y,s)) block gives elementary alternating outputs in (x,y) at coordinates (1,2,6) and a separate vector output equal to ((s x_0,s x_2,s x_1)) at coordinates (3,4,5) in characteristic two.

The vector output pairs to (s\operatorname{dot}(x,z)) against `singularThreeVectorOutput z`. Setting (y=0) and (s=1) shows that the third coefficients of the surviving labels separate these three output directions. The second use of block substitution is carried out on the subtype of labels surviving the first deletion, so the three new deletions are disjoint from the first three. The second graph corrects the output probes by vector-output probes. At (s=0), the correction probes pair to zero with the output. The alternating products therefore still belong to the span of the remaining products with nonzero factors.

`exterior_three_length` requires at least five surviving products. The two disjoint sets of three pivot labels give (11\le r) in `canonicalSingularThree_length`. Taking a minimal decomposition and transporting the first-input subspace via the singular-space comparison gives the same lower bound on every totally singular three-space in characteristic two. A stronger bound of twelve used later in the written rank-19 proof requires the separate Gale and pole argument.

[Written proof](../../proofs/smooth_six_circuit_two_short_roots.pdf) · [Written proof](../../proofs/totally_singular_four_space_exclusion.pdf)
