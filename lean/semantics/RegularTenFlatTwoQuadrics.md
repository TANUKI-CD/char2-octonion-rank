# Two-quadrics interface

Module: `RegularTenFlatTwoQuadrics`. It contains a definition and no theorem.

`RegularTenFlatTwoQuadrics F` is stated for `[Field F] [CharP F 2] [IsAlgClosed F]`.

**Hypotheses.**
* `h : ZornRegularTenFlatCanonical d T` is a canonical regular ten-label flat.
* Both sides of `P = regularTenFlatPairedData h` are of common-factor type.

**Conclusion.** There are matrices `M₁, M₂` with the following properties.
* The quadratic forms `v ↦ bil M v v` vanish at all ten square-root columns `P.r t`.
* These two forms are linearly independent as functions on `F⁴`.

**Meaning.** The space `I₂` of quadrics through the ten points `[rₜ] ∈ ℙ³` has dimension at least
two. Together with `regularTenFlat_commonFactor_incidence`, which gives `dim I₂ ≤ 2`, this would give
`dim I₂ = 2`. The final proof does not use this statement, and no written note states it.

**Status.** Open proof obligation, not an axiom.
