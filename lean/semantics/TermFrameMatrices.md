# Matrix form of the fixed frames

`gale_twelve_term_completion_matrices` writes the two fixed linear frames in the coordinate bases indexed by the twelve labels and by `Fin 8 ⊕ Fin 4`. The input frame `A` maps from completed coordinates to labels, and the output frame `E` maps from labels to completed coordinates. The two inverse matrices `A'` and `E'` satisfy all four two-sided products.

The left eight columns of `A` are the rows of the original input evaluation map viewed as a matrix. The upper eight rows of `E` are the original output map. These identities put the original slice in the upper-left block of the completed pencil. The original input and output maps are assumed injective and surjective respectively, and the cardinality hypothesis gives the dimension of the complementary blocks.
