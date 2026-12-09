# The Schur inequality for actual Zorn slices

[Lean source](../OctonionRank/LowerBound/FiveCircuitRadical.lean)

`L` is a set of labels of a length-eighteen decomposition `d` such that every label outside `L` vanishes on the first-input subspace `W`. The coefficient maps are the existing `conicTermInput d L` (second covectors) and `conicTermOutput d L` (output columns); `zorn_local_slice_apply` is the factorization `zorn y v = Σ_{t∈L} α_t(y) β_t(v) c_t` for `y ∈ W`. The adjugate is conjugate left multiplication `zornConjLeft` with scalar `zornNorm`, so `G0 = L_{x̄}`, `G1 w = L_{w̄}`, `G2 = 0`, `n = N`.

`zorn_radical_schur_rank_bound` applies `schur_polarized_rank_bound` at a null `x ∈ W` orthogonal to `W`, for a pair `p,q ∈ W` of nonzero polar pairing. Inactive labels need a zero Gale row on one side.

`zorn_radical_label_count` (input side): if every local label inactive at `x` has an opposing second input supported on it alone among `L` and is active somewhere on `W`, and the active output columns span the output space, then `28 ≤ 2|L| + #inactive`. With no inactive labels this is the entirely active obstruction `|L| ≥ 14` of `null_radical_schur_obstruction.tex`; with `δ` inactive labels it is `4 - δ ≤ 2(|L| - 12)`, the conclusion of `lem:one-inactive`. The exactness `ker L̄_x = im L_x` of Zorn null slices and the residue `L̄_x c_j = 0` (derived from the polarized composition identity) provide the needed column condition.

`zorn_local_maps_bijective`: at a regular input of `W` the local maps are injective/surjective. `exists_regular_of_polar_ne_zero`: a subspace with a nonzero polar pair has a regular vector.

[Written proof](../../proofs/null_radical_schur_obstruction.pdf)
