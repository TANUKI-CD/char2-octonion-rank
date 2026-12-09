# Corollary cor:five with totally singular radical

[Lean source](../OctonionRank/LowerBound/FiveCircuitCorFive.lean)

`half_exists_of_other` (F): if `T_u` carries an exceptional label so does `T_v`; otherwise a generic radical input has exactly one inactive label with a zero Gale row on one side, contradicting `lem:one-inactive` with `r = 13, δ = 1` (input or output form of the count).

`two_sparse_same_mode_impossible`: two such inputs in one mode span a pencil supported on at most seven labels.

`cor_five_singular`: there are distinct labels `e₁, e₂ ∉ E`, exactly the local labels vanishing on `R`, one vanishing on each half; a second input `y` with `β_t(y) = 0` for local `t ≠ e₁` and `β_{e₁}(y) = 1`; an output covector `z` (as a vector, `dot (d.c t) z`) with `z(c_t) = 0` for local `t ≠ e₂` and `z(c_{e₂}) = 1`; and `dot (zorn x y) z = 0` for all `x`. This is `cor:five` for the case of null radical norm. The claim that `E` lies in both supports is not needed and not proved. The case of nonzero radical norm is not covered (see the report).

[Written proof](../../proofs/twelve_singular_and_four_circuits.pdf)
