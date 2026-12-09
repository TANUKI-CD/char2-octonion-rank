# Polynomial case analysis of the G2 corner

[CoincidentG2Cases.lean](../OctonionRank/LowerBound/CoincidentG2Cases.lean), used by
[CoincidentG2Main](CoincidentG2Main.md).

`g2_cases` (`[CharP F 2] [IsAlgClosed F]`) is pure univariate algebra over `F`.

Data:
* a finset `T` of labels with `9 ≤ |T|`, parameters `τ`, and values `Z`;
* every `τ`-fiber of `T` has at most 2 elements;
* two labels of `T` with equal `(τ, Z)` are equal;
* scalars `λ ≠ 0, ξ, η, μ`, polynomials `X, Y, M` of degree at most 2, and `m` of degree at most 1
  with `m(0) ≠ 0`;
* on `T`: `Z² = λ²τ²(X(τ) + ξZ)` and `(M(τ) + μZ)² = m(τ)²(Y(τ) + ηZ)`.

Conclusion: `False`, provided the three terminal hypotheses are refuted:
* `hQ`: no `k` with `deg k ≤ 2` has `Z = k(τ)` on four labels of `T`;
* `hM0`: not `ξ = η = 0`;
* `hL`: not (`μ = 0` and `M = m k` with `deg k ≤ 1`).

The caller ([CoincidentG2Main](CoincidentG2Main.md)) refutes them by `conicP`, `indepM`, and `indepL'`.

Proof. `μ²·(plus) + (minus)` cancels `Z²` in characteristic 2. This gives `E(τ)Z + Φ(τ) = 0` on `T`,
where `E = μ²λ²ξ X² + η m²` (degree at most 2) and `Φ = μ²λ²X² X + M² + m² Y` (degree at most 4).
If two labels share `τ = e`, their `Z` differ, so `E(e) = Φ(e) = 0` (`hdouble`).

* `E ≢ 0`. Let `I = Φ² + A Φ E + B E²` with `A = λ²ξ X²` and `B = λ²X² X`; it has degree at most 8.
  At each label, `I(τ) = E²·(plus relation) + (…)·(E Z + Φ)`, so `I(τ) = 0`. At a doubled parameter,
  `(X − e)² ∣ I`. Since `|T| ≥ 9`, `g2_card_le_natDegree` forces `I = 0`. `g2_poly_quotient` then gives
  `Φ = E k` with `k² + A k + B = 0`, so `deg k ≤ 2`. Labels of `T` with `E(τ) = 0` number at most
  `2·deg E ≤ 4` (`g2_fiber_pow`). On the other labels (at least 5), `Z = −k(τ)`. This contradicts `hQ`.
* `E ≡ 0`. Evaluating at `0` gives `η m(0)² = 0`, so `η = 0`. Evaluating at `1` then gives
  `μ²λ²ξ = 0`. `Φ` vanishes at every `τₜ`, `t ∈ T`, so `|T| ≤ 2·4 = 8` unless `Φ = 0`; hence `Φ = 0`.
  If `ξ = 0`, this contradicts `hM0`. If `μ = 0`, then `M² + m² Y = 0`, and `g2_poly_quotient` (with
  `A = 0`, `B = Y`) gives `M = m k` with `k² + Y = 0`, so `deg k ≤ 1`. This contradicts `hL`.

The non-vanishing `m(0) ≠ 0` (that is, `P ≠ 0`) is what forces `η = 0`. Without it (the scroll case),
`E ≡ 0` is possible with `η ≠ 0`, and the Frobenius argument of `coincident_scroll_false` is needed.

[Written proof](../../proofs/common_factor_diagonal_obstruction.pdf)
