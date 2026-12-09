# Ordinary rank on a totally singular four-space

[SingularFour.lean](../OctonionRank/LowerBound/SingularFour.lean) restricts the first input of the actual Zorn tensor to columns (e_0,e_1,e_2,e_3). In the Zorn coordinate order ((a,u_0,u_1,u_2,v_0,v_1,v_2,b)), these columns occupy the (a,u) coordinates. The norm vanishes on their entire span.

On the second-input scalar block ((c,0,0,0,v_0,v_1,v_2,0)), direct multiplication is supported at output coordinate (0) and gives the dot product on four coordinates there. Thus second factors from every decomposition separate that block. Lean uses the selected-evaluation graph to remove four actual summand labels.

The complementary second-input block occupies the (u) coordinates and the final scalar coordinate. The six values at the output coordinates indexed by `singularFourOutputIndex` are the six elementary alternating products in characteristic two. The scalar block has output zero at each of those coordinates, so the graph correction leaves all six alternating products. The span of the products of the remaining labels with both factors nonzero contains the full alternating space. `exterior_four_length` requires at least nine remaining labels. This gives (13) in `canonicalSingularFour_length` for every decomposition and hence in `canonicalSingularFour_lower` for tensor rank.

[SingularTransport.lean](../OctonionRank/LowerBound/SingularTransport.lean) extends the lower bound to every totally singular matrix image of dimension four. The matrix parametrization may have redundant columns. The statement measures the image dimension and uses restriction monotonicity with respect to images.

[Written proof](../../proofs/smooth_six_circuit_two_short_roots.pdf) · [Written proof](../../proofs/totally_singular_four_space_exclusion.pdf)
