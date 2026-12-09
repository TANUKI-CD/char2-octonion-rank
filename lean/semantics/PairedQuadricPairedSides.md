# Case theorems for Hodge-paired sides

All statements are for `[Field F] [CharP F 2] [IsAlgClosed F]` and arbitrary sides
`s₁ s₂ : RegularSide F` with `hp : HodgePaired s₁ s₂` (see `PairedQuadricExclusion.md`).

* `RegularSide.SmoothSide s` (`PairedQuadricSmoothSideNodes`): independent dyads, nonzero
  factors, four-dimensional polar span, and every polar part `x yᵀ + y xᵀ` has `M₀₁ = M₂₃ = 0`
  (polar span `P ∧ Q`, smooth Pfaffian quadric). `SmoothSide.nodes : SmoothNodes F` records the
  ten mixed blocks `u t` (rank one) and the linear diagonal maps `LP, LQ` with the split
  conditions of `regular_pencil_paired_quadrics` eq. (FG) in annihilator form.
* `RegularSide.ConeSide s` (`PairedQuadricConeSide`): same, with `M₂₃ = 0, M₀₂ = M₁₃` (quadric
  cone); `ConeSide.nodes : ConeNodes F` records cone coordinates `w = (a,b,c,d)` with `b² = cd` and
  the node identities `N1, N2, N3`.
* `smooth_cf_pair_false (h₁ : s₁.SmoothSide) (hx₂ : ∀ t, s₂.x t ≠ 0) (hcf : s₂.CommonFactor F)`
  (`PairedQuadricSmoothCFMain`): `regular_pencil_paired_quadrics`, section "A smooth side cannot
  pair with a common factor". The square-coefficient maps factor through the projected diagonal
  of the common-factor side (curve dichotomy `cf_dichotomy_nodes`, conic obstruction
  `cf_conic_false`), which contradicts the Hodge pairing (`smooth_cf_final`).
* `cone_cf_pair_false (h₁ : s₁.ConeSide) (hx₂) (hcf)` (`PairedQuadricConeCF`):
  `cone_with_common_factor_exclusion`. Generic curve dichotomy `NodeCurve.curve_cross` on the cone
  curve `(B, XA, A, X²A)`; the relations `(O1), (O2)` force explicit shapes; the cross identity
  modulo `A²` and the comparison of value and derivative at the double root of `A`
  (`value_deriv_contra`) give `δ B(z) = 0` with `δ ≠ 0`, `B(z) ≠ 0`.
* `smooth_cone_pair_false (h₁ : s₁.SmoothSide) (h₂ : s₂.ConeSide)` (`PairedQuadricSmoothCone`):
  `thm:types`. The quadrics through the ten nodes of the smooth side are multiples of `det`
  (`unique22_nodes`), whereas the cone side puts them on the two independent quadrics `b² + cd`
  and `c L₂ + d L₃`; the latter forces the degenerate shape excluded by `ConeNodes.nondeg`.
* `smooth_smooth_pair_false (h₁ : s₁.SmoothSide) (h₂ : s₂.SmoothSide)` (`PairedQuadricSmoothSmooth`):
  `smooth_polar_pair_exclusion`, see `PairedQuadricSmoothPairCore.md` and
  `PairedQuadricSmoothCore.md`.

Uniqueness tools for smooth nodes (no chart needed): `unique22_nodes` (`(2,2)`-forms through the
nodes are multiples of `det`), `unique31_nodes`, `unique13_nodes` (`PairedQuadricSmoothPairDiag`:
a square-coefficient map splitting at all nodes is a multiple of `LP`, resp. `LQ`),
`left_ker_unique`, `right_ker_unique`, `polar_ne` (distinct nodes have distinct left and right
kernels and are not polar-orthogonal for `det`). These are the auditor's "direct bidegree
argument": restrictions to the graph of degree at most nine vanish identically.
