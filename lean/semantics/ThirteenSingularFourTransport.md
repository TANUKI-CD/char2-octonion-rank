# Moving a decomposition to the standard singular four-space

[ThirteenSingularFourTransport.lean](../OctonionRank/LowerBound/ThirteenSingularFourTransport.lean) transports ordinary decompositions of the Zorn tensor, keeping the label positions, the length, and the labels' activity pattern.

`exists_conjugate_decomposition` gives a decomposition `d'` with `dot (d'.a t) x = dot (d.a t) (x̄)`. It is the trilinear exchange of the second and third modes. `exists_swapped_decomposition` exchanges the first two modes. The new first coefficients are the old second coefficients composed with conjugation, and the new output factors are the conjugated old ones. `exists_autotopy_decomposition` composes first coefficients with the inverse of an autotopy's first component. `exists_reflection_decomposition` and `exists_reflectionProduct_decomposition` combine these. A norm reflection is conjugation followed by the first component of the normalized Moufang autotopy.

`exists_decomposition_standard_singular_four` takes any totally singular four-dimensional `W` and a decomposition `d`. It returns a decomposition `d'` of the same length with `SingularFourLocal.active d' = subspaceSupport d.a W` as sets of positions. The reflection product mapping `W` onto the standard space comes from `zorn_reflectionProduct_maps_singular_subspaces`. This covers both families of maximal totally singular subspaces, as the written "triality, using adjunction if needed" requires.

[Written proof](../../proofs/totally_singular_four_space_exclusion.pdf)
