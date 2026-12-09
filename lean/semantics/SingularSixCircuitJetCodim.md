# Independence of jet conditions at distinct points

`jetVanishingSubspace D X s` is the space of degree-`D` forms vanishing to order `s x` at each `x ∈ X`, read in fixed frames. `jet_codim_lower` states: for pairwise non-proportional nonzero points and `∑ s_x ≤ D`, the codimension of this subspace in the degree-`D` forms is at least `∑ C(s_x+1,2)`. The proof is explicit interpolation. `jetForm x (i,j)` is the product of the frame forms `u^i v^j` with powers of separating forms `separatingForm` that vanish at the other points and equal one at `x`. These forms vanish to high order at the other points (`jetForm_high_at_other`). At `x` they are the monomial `u^i v^j` times a unit (`jetUnit_constantCoeff`), so they are independent modulo the jet-vanishing subspace. `lowPairs_card` counts the `C(s+1,2)` exponent pairs.

[Written proof](../../proofs/singular_three_space_gale_poles.pdf)
