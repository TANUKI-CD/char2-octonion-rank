# Polarization at an actual reducible radical

`zorn_reducible_radical_schur_polarization` assumes a reducible hyperbolic frame in the first mode, with radical vector `z`, and twelve surviving labels with fixed completed frames. The label hypotheses give zero evaluation outside the survivors, at least one nonzero evaluation among the three frame vectors on every survivor, and purity of each label vanishing at `z`.

For a regular direction `s • p + t • q`, the two hyperbolic coordinates are nonzero. Purity then ensures every exceptional slope is nonzero, and the two pure-group identities cancel the residues. This supplies both hypotheses needed for the actual cleared radical pencil. The coefficient theorem makes the numerator's constant coefficient a single matrix `R` and its linear coefficient a single linear map `T` on directions.

The proof selects three regular directions given by two directions and their sum with nonzero polar pairing. The coefficient `K₂` is additive on them by the characteristic-two square identity. Polarization bounds the rank of `R` by twice the rank of `K₀`. It also retains the equality `rank(K₀) + 4 = rank(R) + k`, where `k` counts the exceptional survivors. These statements refer to ordinary ranks of the matrices over the base field.

[Written proof](../../proofs/reducible_six_circuit.pdf)
