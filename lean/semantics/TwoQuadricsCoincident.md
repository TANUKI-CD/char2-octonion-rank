# The coincident-scroll exclusion

[TwoQuadricsCoincident.lean](../OctonionRank/LowerBound/TwoQuadricsCoincident.lean) closes the
"coincident scroll" case of the cuspidal-quartic step. The statement is purely about ten vectors and
some covectors. [Written proof](../../proofs/common_factor_quartic_intersection.pdf)

`coincident_scroll_false` (`[Field F] [CharP F 2]`):
* `r : Fin 10 → Vec 4 F` are the square-root columns; `four` says a covector vanishing at four of them
  is zero (every four independent).
* `xA, xB, x3` are the plus diagonal roots (the linear forms `γ₊φ` for a basis `A, B, C` of `a₊^⊥`),
  `xA, xB, y3` the minus ones (the minus basis is normalized so its first two diagonal roots are `xA, xB`).
  `hM`: these four forms are a basis of covectors; this encodes that the two kernel lines `K₊, K₋` differ.
* `lA, lB, l3` are the plus polar roots, independent (`hl`). The minus polar roots are `c·lA, c·lB, m3`,
  `c ≠ 0`: this is the coincidence of the plus and minus scrolls.
* `p1, p2, p3` are the three 2×2 minors of `(xA, xB, x3) ∧ (lA, lB, l3)^[2]` at every label (the split
  condition: polar square vector proportional to the diagonal root vector); `m1, m2` are the two minus
  minors involving `y3` (the third minus minor is `c²·p1`).
* Linear independence of `c • lA, c • lB, m3` is not assumed; it is not needed.

Proof. `kill_card`: `m` independent covectors kill at most `4 - m` of the `rₜ` (choose `m - 1` further
labels and a nonzero combination killing them). Hence at most one label has `(xA,xB,x3)(rₜ) = 0`, at most
one has `(xA,xB,y3)(rₜ) = 0`, and at most two have `lA(rₜ) = lB(rₜ) = 0`. On the remaining six or more
labels, `triple_scalar` turns each side's minors into `g = κ ℓ^[2]` with `κ ≠ 0`, the scalar being read
off a coordinate `A` or `B` where `ℓ` is nonzero; the coincidence makes the plus and minus scalars equal.
So `M rₜ = κₜ (N rₜ)^[2]` with `M = (xA, xB, x3, y3)` invertible and `N = (lA, lB, l3, c⁻¹ m3)`, and
`frobenius_fixed_six` ([note](TwoQuadricsFrobenius.md)) gives the contradiction.
`coincident_scroll_core` is the same theorem with indexed families and the full proportionality
relations as hypotheses.

[TwoQuadricsPolarRoot.lean](../OctonionRank/LowerBound/TwoQuadricsPolarRoot.lean) supplies the bridge
from a `RegularSide` with common factor `a`: `side_roots` gives linear forms `γ φ` with
`(φ·xₜ)(ψ·yₜ) = (γφ·rₜ)(γψ·rₜ)` for `φ, ψ ⊥ a` (pointwise form of `side_root`) and, for a fixed covector
`χ`, linear forms `ℓ φ` with `(χ·xₜ)(φ·yₜ) + (φ·xₜ)(χ·yₜ) = (ℓφ·rₜ)²` (the polar values are
relation-orthogonal). `side_polar_prop` shows that the polar values are proportional to the diagonal
roots, `(pol φ)(γψ·r) = (pol ψ)(γφ·r)`; with `χ·a = 1` this is the split condition used above.
