# Combining the smooth and reducible six-circuit exclusions

`zornSixCircuitSmooth` says that each circuit has a smooth projective norm conic. For each nonzero zero of the norm in its annihilator, the polar form against some vector in the same annihilator is nonzero. A failure gives a nonzero null radical vector.

`zorn_six_circuits_in_first_mode_are_smooth` rules out that failure. The polar form on the annihilator has a nonzero pair because a polar-zero annihilator would be totally singular, which is excluded by hypothesis. The three-dimensional frame theorem gives two hyperbolic vectors and the null radical in exactly the form required by the reducible contradiction.

The mode changes preserve zero evaluations on corresponding labels and preserve the norm of the input. `zorn_circuit_smoothness_transport` verifies explicitly that the label annihilators are images of one another, so they have the same dimensions and their spans give the same circuit ranks. Norm preservation gives polar preservation and transports the smoothness condition. The two output cycles put each coefficient family into the first mode.

`zorn_all_modes_six_wise_independent_of_five_wise_and_no_singular_six` combines those implications with the smooth-circuit contradiction. At a six-label set, a rank defect would give a six-circuit because every five-label subset is independent. Each resulting circuit is smooth, so its contradiction gives rank six. The theorem requires five-wise independence and absence of totally singular six-circuits in every mode.

[Written proof](../../proofs/reducible_six_circuit.pdf) · [Written proof](../../proofs/smooth_six_circuit_two_short_roots.pdf)
