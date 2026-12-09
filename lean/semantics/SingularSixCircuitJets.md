# Charts, orders of vanishing, and point frames

Infrastructure for computing local charges by elementary interpolation.

`chartAt x a b` substitutes `x + u a + v b` into a ternary polynomial, giving a polynomial in the two chart variables `u, v`. `VanishesToOrder x a b p s` means that this chart polynomial has no monomial of total degree below `s` (`HighOrder`). For homogeneous `p` and a frame `(x,a,b)` of `F³` this is the usual order of vanishing of `p` at the projective point `[x]`. `HighOrder` is closed under sums, scalar multiples, and products, with orders adding (`highOrder_mul`). `eq_zero_of_unit_mul_highOrder` says that a factor with nonzero constant term cannot raise the order of a low-degree polynomial.

`linForm c` is the linear form `∑ cᵢ Xᵢ`. `PointFrame x` packages a basis `(x,a,b)` with dual forms `m,u,v`. `exists_pointFrame` constructs one for every nonzero `x`, and `PointFrame.decompose` writes `y = m(y)x + u(y)a + v(y)b`.

[Written proof](../../proofs/singular_three_space_gale_poles.pdf)
