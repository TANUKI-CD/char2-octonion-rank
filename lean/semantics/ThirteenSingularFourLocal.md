# Local structure of a thirteen-label singular four-space

[ThirteenSingularFourLocal.lean](../OctonionRank/LowerBound/ThirteenSingularFourLocal.lean) works with an arbitrary decomposition `d` of the Zorn tensor of any length `r`. It uses the standard totally singular four-space `(x₀,x₁,x₂,x₃,0,0,0,0)` of first inputs, the range of `canonicalSingularFour`.

`SingularFourLocal.active d` is `subspaceSupport d.a` of this space. It is the set of label positions whose first coefficient is nonzero somewhere on it, with proportional labels counted separately. `first d t` is the first coefficient restricted to the four-space. `scalar d t` and `exterior d t` are the second coefficients on the scalar block `(c,0,0,0,y₀,y₁,y₂,0)` and on the exterior block `(0,x₀,x₁,x₂,0,0,0,e)`. `output d t ij` is the output coordinate `singularFourOutputIndex ij` of `d.c t`. These are the written `α_i`, `p_i`, `q_i`, and `z_i`. `scalar_identity` and `exterior_identity` are the two blocks of the restricted tensor. The scalar block is the pairing into output coordinate zero, and the exterior block is the exterior product in six output coordinates.

`exists_pivots` gives four active labels whose scalar coefficients are independent, because the pairing is nondegenerate. With the dual scalar inputs `yv`, `row_relation` says that the exterior output of the input `yv k` vanishes. This is the written relation `α_j ⊗ z_j + ∑_{i∉J} c_ji α_i ⊗ z_i = 0`, with `c_ji = scalar d i (yv j)`.

`nonpivotWedge` is the written exact nine-term exterior algorithm. Its labels are the active labels other than the pivots. Its factors are `first d t` and `exterior d t - ∑ k, c_kt • exterior d (J k)`, and its outputs are `output d t`. It is a `WedgeDecomposition`, and `nonpivot_card` shows that it has nine labels when thirteen labels are active.

[Written proof](../../proofs/totally_singular_four_space_exclusion.pdf)
