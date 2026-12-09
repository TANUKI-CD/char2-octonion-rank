# Null activity exclusions in all three modes

`ZornFiveIndependentNoSingularSix` means that each set of five original factor positions has span dimension five and that each minimal dependent six-set has an annihilator containing a regular vector. The annihilator is the coordinate kernel of the factor family.

`zorn_circuit_conditions_transport` uses an invertible input map with the same zero evaluations at every label and the same norms. It transfers the actual annihilators by that map. The rank identity for a family and its kernel then transports the ranks of every subset, including each five-element deletion of a six-circuit. Norm preservation transports total singularity.

`zorn_exclude_null_activities_all_modes` applies the first-mode support exclusions before and after cyclically moving modes. The coefficient tensor is carried through the polar convention and back to coordinates. The resulting active label sets at the transformed inputs are the original active label sets. The conclusion excludes exactly five, six, and seven active terms at any nonzero null input in each of the three modes.

[Written proof](../../proofs/reducible_six_circuit.pdf) · [Written proof](../../proofs/smooth_six_circuit_two_short_roots.pdf)
