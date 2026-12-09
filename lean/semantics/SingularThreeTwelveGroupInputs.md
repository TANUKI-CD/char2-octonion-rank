# Inputs supported on one group of proportional local forms

[SingularThreeTwelveGroupInputs.lean](../OctonionRank/LowerBound/SingularThreeTwelveGroupInputs.lean).

`ProportionalOn d J ℓ` says that every label of `J` is local and has restricted form `localForm` equal to a multiple of `ℓ`.
- `stt_group_product_rank_one`: suppose `y` is orthogonal to the second factors of all local labels outside `J`. Then `v ↦ zorn (W v) y` has the form `ℓ(v) • M` for one vector `M`. `stt_group_input_scalarBlock` concludes that such a `y` lies in the scalar block `P`, using the coordinate computation `stt_rank_one_scalar` and `ℓ ≠ 0`.
- `stt_group_covector_rank_one` and `stt_group_covector_vectorCoBlock`: the same for output covectors `ζ` orthogonal to the output factors of local labels outside `J`. Such a `ζ` lies in `P'`.

In the Gale language, these are the elements realizing a group's losses `galeLossB` and `galeLossC`. The lemmas show they lie in the blocks where the pencil obstruction applies.

[Written proof](../../proofs/singular_three_space_gale_poles.pdf)
