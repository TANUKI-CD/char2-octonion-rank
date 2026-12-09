# Pfaffian identities in characteristic two

Module `PairedQuadricPfaffian`. [Lean source](../OctonionRank/LowerBound/PairedQuadricPfaffian.lean)

Notation (from `RegularTenFlatPolarBasic` and `RegularTenFlatNoSquareSetup`): for a 4 × 4 matrix,
`altPf M = M₀₁M₂₃ + M₀₂M₁₃ + M₀₃M₁₂` (the Pfaffian, signs dropped because the field has
characteristic two), and `pfPolar M N` is its polarization,
`M₀₁N₂₃ + M₂₃N₀₁ + M₀₂N₁₃ + M₁₃N₀₂ + M₀₃N₁₂ + M₁₂N₀₃`. An alternating matrix in characteristic
two is symmetric with zero diagonal (`IsAltMatrix`). A wedge `a ∧ b` is represented by
`polarPart (dyadMatrix a b) = abᵀ + baᵀ`.

These are the standard facts about decomposable bivectors in `Λ²k⁴`.
[Written proof](../../proofs/regular_pencil_paired_quadrics.pdf) · [Written proof](../../proofs/maximal_flat_polar_obstructions.pdf)

## Statements

* `altPf_add`, `altPf_smul`, `pfPolar_smul_left`, `pfPolar_comm`: `altPf` is a quadratic form with
  polar form `pfPolar`.
* `pfSigned` and `pfSigned_congr_anti`: over any commutative ring, the signed Pfaffian of
  `Z M Zᵀ` is `det Z` times that of `M`, for `M` given by its six upper entries (`antiMat`).
  This is a pure ring identity checked by `ring`.
* `altPf_eq_pfSigned`, `alt_eq_antiMat`: in characteristic two the unsigned and signed Pfaffians
  agree, and an alternating matrix is `antiMat` of its entries.
* `altPf_congr Z hM : altPf (Z M Zᵀ) = det Z · altPf M` and `pfPolar_congr`: the Pfaffian quadric
  and its polar form are relative invariants of congruence. This is why congruence of a side
  preserves the type (smooth, cone, reducible) of its polar span.
* `alt_wedge_columns hM hpf i j : Mᵢⱼ • M = (column i) ∧ (column j)` for alternating `M` with
  `altPf M = 0`. Consequently `exists_wedge_of_altPf_zero`: a nonzero alternating matrix with zero
  Pfaffian is a wedge `a ∧ b`. So the Pfaffian quadric is the Plücker quadric of decomposable
  bivectors.
* `pfPolar_wedge_det a b c d : pfPolar (a ∧ b) (c ∧ d) = det [a, b, c, d]`. The Pfaffian pairing
  of two wedges is the volume of the four vectors.
* `wedge_congr`: `Z (a ∧ b) Zᵀ = (Za) ∧ (Zb)`.
* `exists_unit_of_det_ne_zero`: four vectors with nonzero determinant are sent to the standard
  basis by an invertible matrix.

## Remarks

Quantifiers are universal over all matrices; the alternating hypotheses are explicit premises.
Nothing here depends on the decomposition. The module only collects the linear-algebra input for
the normal forms in [PairedQuadricNormals.md](PairedQuadricNormals.md) and
[PairedQuadricNormalForm.md](PairedQuadricNormalForm.md).
