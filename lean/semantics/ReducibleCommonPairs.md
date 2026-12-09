# The common partition of the three pencils

`two_group_double_root_erasures` verifies that removing a pair from either opposing root partition leaves rank six in the remaining coefficient family. It also returns a nonzero vector in the pencil whose activity is exactly the eight surviving labels. For an exceptional pair this vector is one of the two generators. For a pair of circuit labels it is the difference of the two generators at the corresponding nonzero ratio.

`zorn_two_pair_root_partitions_agree` chooses a nonzero first-pencil vector at the root of any specified label in the ten-label set. Exactly two labels vanish there, and deleting them leaves rank six in both opposing spans. The rank-six pair characterization shows that these two labels are the corresponding pair in both opposing partitions. This yields equality of the two pair fibres for every label and a root realizing that pair in the first pencil.

`zorn_reducible_two_pair_has_common_root_partition` assembles the actual opposing generators, first pencil, and cut-rank facts from a reducible six-circuit. The witnesses are inputs of the original decomposition, and the equalities refer throughout to the original decomposition labels.

[Written proof](../../proofs/reducible_six_circuit.pdf)
