# Octonion contraction after pair cancellation

This module uses the polar-form convention `zornPolar (zorn x y) z` in all statements. The third input is the polar dual of an output coordinate covector when converting from the coordinate decomposition.

`zorn_polar_complement_annihilates_full_null_image` handles a rank-four slice with a totally singular image. The slice sends a six-dimensional trial space `B` into the polar complement of a second six-space `C`. Rank-nullity gives rank at least two on `B` because the full kernel has dimension four. The image on `B` therefore equals the two-dimensional complement of `C`. It pairs to zero with the full slice image, since the latter is totally singular.

`zorn_paired_pencil_vanishing_forces_zero_contraction` takes the three pencils `P`, `Y`, `Z` and the three six-dimensional trial spaces `A`, `B`, `C`. In each given vanishing identity the other two inputs lie in their respective trial spaces. The fixed-slice lemma and the polar adjoint show that the complement of `B` lies in the common second kernel of `P`, and the complement of `C` annihilates the pencil image of `P`. The null-pencil identity makes their full contraction zero. The complement of `C` is a totally singular two-space and also annihilates every product with second input in `Y`. After conjugation, both `Y` and the complement of `B` lie in its two-dimensional common kernel. Their dimensions give equality. Applying the fixed-slice lemma in the third mode with pencil `Z` now gives zero contraction for arbitrary first input and the full pencils `Y` and `Z`.

This realizes the last geometric step by comparing the image on a six-space with the full rank-four image of each slice.

[Written proof](../../proofs/reducible_six_circuit.pdf)
