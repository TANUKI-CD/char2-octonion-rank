# Pfaffian normals of a four-dimensional polar span

Module `PairedQuadricNormals`. [Lean source](../OctonionRank/LowerBound/PairedQuadricNormals.lean)

## Statements

* `coordsToAlt u` builds the alternating matrix with coordinates
  `u = (M₀₁, M₀₂, M₀₃, M₁₂, M₁₃, M₂₃)`. It is inverse to `pfCoordinates` on alternating matrices
  (`coordsToAlt_pfCoordinates`, `pfCoordinates_coordsToAlt`), and `pfPolarForm_coords` identifies
  `pfPolar` with the bilinear form `pfPolarForm` on `F⁶`.
* `exists_normals U hU h4`: for a four-dimensional subspace `U` of the alternating matrices there
  are two alternating matrices `N₁, N₂`, linearly independent, with `pfPolar Nᵢ M = 0` for every
  `M ∈ U`.
  * Proof: `pfPolarForm` is nondegenerate on `F⁶` (`pfPolarForm_nondegenerate`), so the orthogonal
    complement of the four-dimensional image of `U` has dimension two; take a basis.
* `exists_wedge_completion a b hne`: if `a ∧ b ≠ 0`, there are `c, d` with
  `det [a, b, c, d] ≠ 0`. Proof: some coordinate of `a ∧ b` is nonzero, and by
  `pfPolar_wedge_det` the determinant with two standard vectors reads off that coordinate.

## Use

Both results feed `exists_polar_normal_form` ([PairedQuadricNormalForm.md](PairedQuadricNormalForm.md)):
an isotropic normal is a wedge `a ∧ b`, which is completed to a basis and moved to `e₀ ∧ e₁`.

[Written proof](../../proofs/regular_pencil_paired_quadrics.pdf)
