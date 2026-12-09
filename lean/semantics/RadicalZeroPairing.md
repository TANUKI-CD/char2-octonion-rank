# Rank loss when the two opposing kernels contract to zero

`conjugate_image_of_active_span_eq_completed_corner` identifies the image of the active output span under conjugate left multiplication. Because the input completion has a right inverse, the top row of the completed evaluation has precisely the active output span as its range. This top row consists of the actual slice and the upper-right corner. Conjugate left multiplication kills the first block at a null input, leaving exactly its product with the upper-right corner.

`zorn_radical_rank_bound_of_zero_opposing_pairing` assumes zero full contraction for every pair of opposing kernel inputs. Choose a conjugate-slice preimage of any vector in the second kernel. The scalar pairing at the radical and a first input with polar value one show that this preimage is annihilated by every vector in the output kernel. It therefore lies in the active output span by double annihilation. The preceding range identity places the second kernel in the image of the conjugate upper-right product. The lower-left block kills that kernel. Combining those rank losses gives the stronger inequality `rank(R) + dB + dC ≤ 4` when all the opposing contractions vanish.

[Written proof](../../proofs/reducible_six_circuit.pdf)
