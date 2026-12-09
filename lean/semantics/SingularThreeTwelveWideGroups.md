# Groups have at most three labels

[SingularThreeTwelveWideGroups.lean](../OctonionRank/LowerBound/SingularThreeTwelveWideGroups.lean).

`sttLabels d J` turns a set of local labels (elements of the subtype `canonicalLocal d`) into the underlying set of labels in `Fin 18`, with the same card. `group_proportional` gives each group of `formGroups (localForm d)` a nonzero form `ℓ` with `ProportionalOn`.

`group_card_le_three` (eleven local labels, `F` infinite): every group has at most three labels. With four or more, all of them would vanish on the plane `W ∩ ker ℓ`, which `stt_canonical_plane_killed` forbids.

[Written proof](../../proofs/singular_three_space_gale_poles.pdf)
