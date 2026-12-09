# The terminal polynomial of the six-label dependence argument

Module: [SixLabelPolynomialContradiction.lean](../OctonionRank/LowerBound/SixLabelPolynomialContradiction.lean).
It imports only Mathlib and works over any field `K` of characteristic two. Algebraic closure
is not needed. Its only user is `RegularTenFlatCuspTerminal`, which applies it with
`points = image of τ` (ten distinct cusp parameters). See
[RegularTenFlatCuspTerminal.md](RegularTenFlatCuspTerminal.md).

## `six_label_scalar_identity`

This is a statement about scalars `t, f, c, g, a, h, u, l, δ`. Suppose one of the two local
alternatives holds.
1. `c = 0`, and `f = 0` or `f = t²ha`.
2. There are `s, s'` with:
   * `ss' = δ²`;
   * `(s+s')c = t⁴h²`;
   * `f² = c(g²u + a²s)`;
   * `cl² + t⁴h²u = 0`.

Then `f² + cg²u + t²haf + acgl + ca²δ = 0`.

Proof of case 2. Put `z = f² + cg²u = ca²s`. The Artin–Schreier relation
`s² + (s+s')s + δ² = 0` gives `z² + t⁴h²a²z + c²a⁴δ² = 0`. The split relation `cl² = t⁴h²u`
rewrites the middle term. The left side is then the square of the target expression, by Frobenius
additivity. In case 1 the expression reduces to `f(f + t²ha)`.

## `six_label_polynomial_contradiction`

Data:
* a finite set `points ⊆ K` with more than 8 elements;
* polynomials `f, c, g, a, h, u, l, δ ∈ K[X]`.

Degree hypotheses:
* `deg f ≤ 4` and `deg c ≤ 2`;
* `deg g, deg a, deg h ≤ 1`;
* `deg u, deg l, deg δ ≤ 4`.

Coefficient hypotheses:
* the linear coefficients of `cu`, `cl`, and `cδ` vanish;
* the constant coefficient of `cl` is nonzero;
* the linear coefficient of `ag` is nonzero.

Local hypothesis: at every point `t`, the alternatives of the scalar identity hold with all
polynomials evaluated at `t`.

Conclusion: `False`.

Proof. `p = f² + cg²u + X²haf + acgl + ca²δ` has degree at most 8. Squares have no linear
coefficient, and neither does `X²haf`. So the linear coefficient of `p` is
`(ag)₁ · (cl)₀ ≠ 0`, and `p ≠ 0`. By the scalar identity every point is a root, which gives more
than 8 roots.

[Written proof](../../proofs/six_label_dependence.pdf)

## Differences from the written version

* The paper writes `s + s' = t⁴h²/C`. Lean states `(s+s')c = t⁴h²` and does not require
  `c ≠ 0` in that alternative. This is a weaker hypothesis, and the identity still holds.
* The paper uses ten distinct parameters. Lean needs only more than eight.
* Deriving the degree and coefficient hypotheses from the cusp normal form is the job of the
  caller (`RegularTenFlatCuspTerminal`), not of this module.
