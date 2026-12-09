# Counting labels on subspaces and pairs

[SubspaceSupport.lean](../OctonionRank/LowerBound/SubspaceSupport.lean) defines the support of a subspace as the finite set of labels whose linear form is nonzero at some vector of that subspace. The cardinality counts summand positions even when several factors are equal or proportional. A label is absent exactly when its factor vanishes on every vector of the subspace.

For a basis matrix (A), `killedTerms_compl_subspaceSupport` proves that the killed labels in the first-input restriction are exactly the complement of its image support. The forward direction expands any image vector as a linear combination of the columns. The reverse direction evaluates on the coordinate vector mapping to each column. `restriction_rank_le_subspaceSupport` then applies the existing deletion theorem. This works for arbitrary column maps, including maps with redundant columns. `exists_basis_columns` supplies an injective matrix parametrization when only a subspace and its dimension are given.

The subspace support lower bounds apply this relation to the intrinsic tensor rank bounds. The totally singular three- and four-dimensional bounds require characteristic two. The nonnull bound requires an algebraically closed field and has value (dim W+9). The two-dimensional bound applies to every subspace of dimension at least two over an infinite field.

`zorn_pair_active_card_lower` uses the actual span of two vectors on distinct projective lines. Its support is contained in the union of their individual active labels, so that union contains at least eight labels. Two distinct projective inputs each using four labels must consequently have disjoint supports. This conclusion concerns inputs in the same mode.

[Written proof](../../proofs/smooth_six_circuit_two_short_roots.pdf) · [Written proof](../../proofs/totally_singular_four_space_exclusion.pdf)
