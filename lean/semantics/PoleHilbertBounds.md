# Degree balance for the pole-vector Hilbert estimates

`planeHilbertTwice n` is twice the dimension of degree-`n` ternary forms for nonnegative `n`. The two polynomial identities encode the homogeneous kernel dimensions in the canonical singular three-space model after accounting for its scalar, exterior, and free input coordinates. The rank-seven case has correction `-10 n - 8` in the doubled dimension and rank eight has correction `-12 n - 10`.

`pole_hilbert_slope_nonnegative` takes the resulting upper estimate on twice a nonnegative quotient dimension for every sufficiently large degree. A negative slope would violate nonnegativity at a sufficiently large degree. `pole_hilbert_bounds_after_degree_balance` applies this in both opposing modes. The sum of the two degree-plus-residue counts already equals the sum of the two lower bounds, so each attains equality and the constant estimates become `d*d + d + 2` in doubled units.

The statements here perform the polynomial comparison after the graded residue estimate has been supplied. The graded maps and jet interpolation producing that estimate are explained separately.

[Written proof](../../proofs/singular_three_space_gale_poles.pdf)
