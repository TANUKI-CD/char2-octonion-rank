# The two-column test in a tangent direction

[Lean source](../OctonionRank/LowerBound/DualTangentMixedPair.lean)

`mixed_pair_at_tangent_direction` holds over `[Field F] [CharP F 2] [IsAlgClosed F]`. Its hypotheses:
- `d` is a length-eighteen decomposition with `ZornSixWise d`, `ZornNoTenFlat d`, and `ZornNoShort d`;
- `p` is nonzero, null, and active on at most twelve labels;
- `q` satisfies `B(p,q) = 0` and is killed by every label inactive at `p`;
- `m`, `y`, and `z` satisfy `B(p,m) = 1`, `B(p,y) = B(p,z) = 0`, and `B(y,z) = 1`, and are killed by every inactive label other than `i` and `j`.

The conclusion is `b_i·(q̄ c_i) = 0` and `b_i·(q̄ c_j) = 0`. That is, the mixed covectors `M_{b_i}(c_i)` and `M_{b_i}(c_j)` also vanish at `q`, a direction in which the norm vanishes only to first order.

## Proof

- `dualDecomposition d` is the same decomposition read over the dual numbers `F[ε]` ([DualNumberVectors.md](DualNumberVectors.md)).
- The point `x = p + εq` is null, since `N(p + εq) = N(p) + εB(p,q)` (`norm_dual_point`). Every label inactive at `p` vanishes at `x`.
- `y` and `z` are replaced by `y − εB(q,y)m` and `z − εB(q,z)m`. These are orthogonal to `x`, and their pairing is a unit of `F[ε]`, which is normalized to `1`.
- `dual_tangent_mixed_test` runs the argument of [TangentMixedPair.md](TangentMixedPair.md) over `F[ε]`:
  - the identities `residue_zorn`, `residue_conjugate`, `residue_tangent_input`, `residue_tangent_output`, `residue_pair_rows`, and `residue_pair_columns` show that every map reduces to its counterpart over `F`;
  - `exact_lift` carries `ker L_x = range L_{x̄}` and the fill hypothesis from `F` to `F[ε]`;
  - `zorn_two_correction_cover` gives the cover over `F[ε]`;
  - `columns_annihilated_in_range` turns the cover into `BA = 0`, using the injectivity and surjectivity proved over `F` by `field_tangent_mixed_test`.
- Taking the `ε`-coefficient of `b·(x̄c)` gives `b·(q̄c)` (`snd_mixed_dual`).

This handles the points of a tangent pencil that are not reached by the null points themselves ([DeletedPlaneMixedPair.md](DeletedPlaneMixedPair.md)).

[Written proof](../../proofs/no_ten_flat_mixed_covectors.pdf)
