# Restriction of chart polynomials to lines

`lineRestrict c` restricts a chart polynomial in `u,v` to the line `t ↦ (c₀t, c₁t)`. Its coefficients are the values of the homogeneous components at `c` (`lineRestrict_coeff`). A polynomial of order `≥ s` restricts to one of trailing degree `≥ s`, with equality along any direction where the initial component does not vanish (`lineRestrict_trailing_ge`, `lineRestrict_trailing_eq`). `exists_common_nonroot` uses `[Infinite F]` to find a single direction avoiding finitely many nonzero polynomials.

[Written proof](../../proofs/singular_three_space_gale_poles.pdf)
