# Column independence and ranks for a paired frame

The labels here are `Fin 5 × Fin 2`. A canonical or weighted combination uses only the two labels with a fixed first coordinate. `pair_combinations_nonzero_and_two_independent` uses independence of each subset of at most four columns. A nontrivial combination on one pair survives synthesis, and a relation between two combinations would give a relation on their four labels. Looking at the two coefficients on one pair gives the contradiction.

`five_pair_frames_have_rank_two_canonical_combinations` translates the geometric column hypotheses directly to the Gale column map. Full rank seven, rank seven after deleting a singleton, and rank six after deleting any pair imply nonzero individual Gale rows and rank one for each pair of rows. The previously verified Gale normalization then gives a nonzero ratio for each pair and a rank-two span of the canonical combinations.

`weighted_pair_frame_has_at_most_one_mismatch` combines those column and quotient results for the five combinations with coefficients `1` and `s i`. It gives the precise membership criterion for the rank-two canonical space and the bound of one on the number of exceptional ratios.

[Written proof](../../proofs/reducible_six_circuit.pdf)
