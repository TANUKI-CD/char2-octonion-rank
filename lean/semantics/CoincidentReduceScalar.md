# Scalar case analysis of the coincident-scroll condition

[CoincidentReduceScalar.lean](../OctonionRank/LowerBound/CoincidentReduceScalar.lean).

Coordinates: `a, b, p, q ∈ F⁴` are the coordinates of `lA, lB, mA, mB` in the basis `(xA, xB, x3, y3)`
(written `a0 … q3`). In these coordinates `c₁(τ) = (τ², 1, 0, 0)`, `c₂(τ) = b + τa`, `c₃(τ) = q + τp`, and
the components 0, 2, 3 of `cross3` of these three vectors are the hypotheses
* `e0`: `(b₃+τa₃)(q₂+τp₂) - (b₂+τa₂)(q₃+τp₃) = 0`,
* `e2`: `(q₃+τp₃)Φ(τ) - (b₃+τa₃)Ψ(τ) = 0`, `e3`: `(b₂+τa₂)Ψ(τ) - (q₂+τp₂)Φ(τ) = 0`,
with `Φ = (b₀+τa₀) - τ²(b₁+τa₁)`, `Ψ = (q₀+τp₀) - τ²(q₁+τp₁)` (Φ(τ) = 0 iff the `⟨xA,xB⟩`-part of
`c₂(τ)` is proportional to `c₁(τ)`). Component 1 is `τ²` times component 0 and is not needed.
Further hypotheses: `ha` (`a ≠ 0`, from `lA ≠ 0`) and `hab` (`b + νa ≠ 0` for all `ν`, from the
independence of `lA, lB`).

`coord_cases` (`[Infinite F] [CharP F 2]`) concludes one of:
1. `CoordProp`: `∃ c, p = c a ∧ q = c b` (coincident pencils);
2. `a₂ = a₃ = b₂ = b₃ = p₂ = p₃ = q₂ = q₃ = 0` (all polar roots in `⟨xA, xB⟩`; closed in
   [CoincidentReduceDimTwo](CoincidentReduceDimTwo.md));
3. `CoordG2`: `∃ μ λ P Q, λ ≠ 0, P ≠ 0`, `b + μa = (λμ², λ, 0, 0)`, `p = (λP, 0, 0, 0) + Q a`,
   `q + μp = (λQμ², λQ, 0, 0) + P a` (the `G2` corner at the finite parameter `μ`: `c₂(μ) = λ c₁(μ)`);
4. `CoordG2Inf`: `∃ λ P Q, λ ≠ 0, Q ≠ 0`, `a = (λ, 0, 0, 0)`, `p = (λP, 0, 0, 0) + Q b`,
   `q = (0, λQ, 0, 0) + P b` (the `G2` corner at `τ = ∞`: `lA = λ xA`).

Proof by the four cases on `ā = (a₂, a₃)`, `b̄ = (b₂, b₃)`:
* `caseA` (`det(ā, b̄) ≠ 0`): `e0`'s coefficients give `p̄ = c ā`, `q̄ = c b̄` with
  `c = (p₂b₃ - p₃b₂)/det`; then `e3` is `(b₂+τa₂)(Ψ - cΦ) = 0`, and `lin_cancel` gives `Ψ = cΦ`.
* `caseB` (`det = 0`, `ā ≠ 0`, so `b̄ = μā`): `e0 = (μ+τ)(a₃W₂ - a₂W₃)` gives `p̄ = πā`, `q̄ = ρā`;
  `e2`/`e3` reduce to `G(τ) = (ρ+τπ)Φ - (μ+τ)Ψ = 0`. At `τ = μ` (char 2) `(ρ+μπ)Φ(μ) = 0`. If
  `ρ + μπ = 0` then `G = (μ+τ)(πΦ - Ψ)` and `(p, q) = π(a, b)`; otherwise `Φ(μ) = 0`, `λ = b₁+μa₁ ≠ 0`
  (by `hab`), `P = ρ+μπ`, `Q = π`, and the coefficient equations of `G` give the `CoordG2` relations.
* `caseC` (`ā = 0`, `b̄ ≠ 0`): `p̄ = πb̄`, `q̄ = ρb̄`, `H = (ρ+τπ)Φ - Ψ = 0`; the `τ⁴` coefficient is
  `πa₁ = 0`. `π = 0` gives `(p, q) = ρ(a, b)`; `π ≠ 0` gives `a₁ = 0`, `λ = a₀ ≠ 0`, `P = ρ`, `Q = π`.
* `caseD` (`ā = b̄ = 0`): `e2`, `e3` read `(q_j + τp_j)Φ = 0` with `Φ ≢ 0` (since `a ≠ 0`), so
  `p̄ = q̄ = 0`.
Characteristic two is used through `two_eq_zero_field` in the `linear_combination` certificates.
This analysis replaces the TwoQuadrics sketch's geometric case distinction (span dimension 4 / O₊ ≠ O₋ /
G2); it shows directly that `span(xA,xB,lA,lB) = span(xA,xB,mA,mB)` under `Coincident`.

[Written proof](../../proofs/common_factor_diagonal_obstruction.pdf)
