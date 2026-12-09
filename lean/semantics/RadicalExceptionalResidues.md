# Residue cancellation in hyperbolic directions

`zorn_radical_pure_group_residue` fixes the group of labels vanishing at `p` and `z` within the twelve surviving labels `L`. Its complementary support is the support of the null pencil spanned by `p,z`. Each label in the group has nonzero evaluation at `q`, by the hypothesis that no surviving label vanishes at all three frame vectors. After applying the Gale cancellation theorem normalized at `q`, inverse weights at `s • p + t • q` factor as `t⁻¹` times the same inverse weights. The resulting weighted sum still vanishes.

`zorn_radical_exceptional_residue` applies this identity to the two pure groups. The purity premise gives their union as the labels vanishing at `z`. The nonvanishing premise makes the two groups disjoint. The weighted pairing on the full exceptional set is therefore zero in the indicated direction. The inverse as a field operation is total. When using this equality for a diagonal inverse numerator, the application additionally proves that the slopes on these labels are nonzero.

[Written proof](../../proofs/null_radical_schur_obstruction.pdf) · [Written proof](../../proofs/reducible_six_circuit.pdf)
