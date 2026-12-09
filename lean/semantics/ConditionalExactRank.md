# Assembling the exclusions into rank nineteen

[ConditionalExactRank.lean](../OctonionRank/Results/ConditionalExactRank.lean) turns the first-mode exclusions into the exact rank.

- `zorn_circuit_conditions_all_modes` takes `ZornNoFiveCircuit F` and `ZornNoSingularSixCircuit F` and proves, for one decomposition `d`, the verified hypothesis package `ZornFiveIndependentNoSingularSix` for each of `d.a`, `d.b`, and `d.c`. That package is five-wise independence plus no totally singular six-circuit.
  - **First family.** Directly from the hypotheses applied to `d`.
  - **Third family.** The output cycle `D` of `d` has first coefficients `D.a`. The verified support identity says `dot (d.c i) x = 0` exactly when `dot (D.a i) (E x) = 0`, for the norm-preserving equivalence `E = zornOutputCycleInputEquiv`. The verified transport lemma `zorn_circuit_conditions_transport` carries the package from `D.a` to `d.c`.
  - **Second family.** Applying the cycle twice gives `G` with `G.a = d.b` literally, since conjugation and polar dualization are involutions.
- `zorn_no_eighteen_of_circuit_exclusions` combines this with the verified theorem `zorn_all_modes_six_wise_independent_of_five_wise_and_no_singular_six`. Its conclusion is six-wise independence in all three modes, which contradicts `ZornSixWiseExcluded F`. So no decomposition of length eighteen exists over `F`.
- `rank_eq_19_characteristicTwo_of_circuit_exclusions` takes the three exclusions over `AlgebraicClosure (ZMod 2)` and gives `tensorRank zornTensor = 19` over every field of characteristic two. It applies the verified descent `rank_eq_19_characteristicTwo_of_no_eighteen`, which uses the weak Nullstellensatz and padding of shorter decompositions with zero terms. The algebraic closure of `ZMod 2` has characteristic two through its algebra map from `ZMod 2`.

`zorn_no_eighteen` uses `zorn_no_eighteen_of_circuit_exclusions` and proves `ZornSixWiseExcluded F` by the two cases on ten-label spans. [UnconditionalExactRank.md](UnconditionalExactRank.md)
