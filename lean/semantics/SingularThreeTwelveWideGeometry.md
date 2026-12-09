# Coordinate blocks around the canonical three-space

[SingularThreeTwelveWideGeometry.lean](../OctonionRank/LowerBound/SingularThreeTwelveWideGeometry.lean).

`sttCoordKernel s` is the coordinate subspace `{x | x j = 0 for j ∈ s}`, of dimension `8 - |s|`. The four blocks of the written wide-case analysis are:
- `sttScalarBlock` (coordinates 1,2,3,7 zero) is the space `P = ⟨e₀,e₄,e₅,e₆⟩` of second inputs killed in the seventh output coordinate.
- `sttVectorCoBlock` (coordinates 0,1,2,6 zero) is the space `P'` of output covectors.
- `sttUOne` (3,4,5,7 zero) is `⟨e₀,e₁,e₂,e₆⟩`.
- `sttUTwo` (4,5,6,7 zero) is `⟨e₀,e₁,e₂,e₃⟩`.

Proved facts:
- `scalarBlock_null` and `vectorCoBlock_null`: every element of these blocks is null.
- `zorn_uTwo_scalarBlock`: for `x ∈ U₂` and `y ∈ P`, `zorn x y` is supported on coordinate 0.
- `zorn_partner_uOne`: the dual statement for `ζ ∈ P'` and `x ∈ U₁`, with coordinate 6.
- `finrank_ker_zornRight_le`: right multiplication by a nonzero null vector has kernel of dimension at most four.
- Dimension counting: `finrank_inf_ker_ge` and `finrank_inf_ge_two`.
- `stt_canonical_plane_killed` (`|canonicalLocal d| ≤ 11`, `F` infinite): no two-dimensional subspace of `W` lies in the common kernel of four or more local first factors. Such a plane would leave a totally singular three-space with fewer than eleven labels.
- `stt_kernel_intersection_obstruction`: let `y ∈ P` and `ζ ∈ P'` be nonzero. No three-dimensional space `U` can be killed by four local labels while also satisfying `zorn x y = 0` and `zorn (ζ-partner) x = 0` on `U`. Its intersection with `W` would be a killed plane.

[Written proof](../../proofs/singular_three_space_gale_poles.pdf)
