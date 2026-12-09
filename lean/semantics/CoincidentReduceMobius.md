# Möbius change of the (A, B) basis of a CuspCore

[CoincidentReduceMobius.lean](../OctonionRank/LowerBound/CoincidentReduceMobius.lean).

`CuspCore.mobius (D) (a b c d : F) (hΔ : a*d + b*c ≠ 0) (hτ : ∀ t, b * D.τ t + d ≠ 0) : CuspCore F`
(`[CharP F 2]`). Mathematically: substitute the homogeneous parameter `(s, t) = (a s' + b t', c s' + d t')`
in `c₁ = s² xB + t² xA`, `c₂ = s lB + t lA`, `c₃ = s mB + t mA`; in characteristic two the cross term of
`c₁` vanishes, so the new data are
`xA' = d² xA + b² xB`, `xB' = c² xA + a² xB`, `lA' = d lA + b lB`, `lB' = c lA + a lB`,
`mA' = d mA + b mB`, `mB' = c mA + a mB`, and the new parameter of label `t` is
`τ'ₜ = (a τₜ + c)/(b τₜ + d)`; `hτ` says no label is sent to `τ' = ∞` (CuspCore parameters are finite).
Unchanged: `r, four, x3, y3, l3, m3, c0`. The Hodge coefficients are rewritten in the new basis:
`α' = (α a² + β c²)/Δ²`, `β' = (α b² + β d²)/Δ²` (same for the primed pair), `Δ = ad + bc`, because
`α xA + β xB = α' xA' + β' xB'` (`comb_eq`; note `Δ² = a²d² + b²c²` in characteristic two).

Every field is re-proved: `par1/par2/par3` (`mob_par1`, `mob_par_lin`), `splitP/splitM` (`mob_split`, using
`par1` and the pencil relation), `hodge` (`comb_eq`), `hodge_ne` (the coefficient map is invertible),
`conicP/conicM` (`conic_transfer`: a quadric in `(xA', xB', x3)` is a quadric in `(xA, xB, x3)` with
coefficients related by an invertible map), `indepM/indepL/indepL'` (`li4_mix`, `li3_mix`: invertible
`2×2` change of the first two vectors). So `mobius` is a genuine symmetry of the `CuspCore` axioms (this
is the "full Möbius group acts" remark of the TwoQuadrics plan, made precise).
Used with `(a,b,c,d) = (1,0,μ,1)` (shift `τ' = τ + μ`) and `(0,1,1,s)` (`τ' = 1/(τ + s)`).

[Written proof](../../proofs/common_factor_diagonal_obstruction.pdf)
