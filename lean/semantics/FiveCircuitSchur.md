# A basis-free second-order Schur obstruction

[Lean source](../OctonionRank/LowerBound/FiveCircuitSchur.lean)

This module replaces the Smith-form and determinant arguments of `null_radical_schur_obstruction.tex`, Lemma `lem:one-inactive` of `twelve_singular_and_four_circuits.tex`, and the inverse-block computations of `five_circuit_compression.tex` by one abstract linear-algebra statement.

**Data.** `ι` is a finite label type and `ι → F` the coordinate space of the terms. `B : Y →ₗ (ι → F)` evaluates the opposing input covectors (`β_t`), `C : (ι → F) →ₗ Z` sums the output columns (`c_t`). The slice at weights `e` is `C ∘ termDiagonal e ∘ B`, that is `Σ_t e_t c_t β_t`. The base weights are `a` (the first-mode values at the base input `x`) and the direction weights are `α w` for `w` in an arbitrary direction space `Wd`, linear in `w`. `G0`, `G1 w`, `G2 w` are the first three Taylor coefficients of an adjugate `Adj(x+sw)` and `n w` the quadratic coefficient of the scalar `ν(x+sw)`; the hypotheses `h0 … h2'` are exactly the coefficient identities of `A·Adj = ν = Adj·A` through order two, with `ν` having no constant or linear term. `G1` must be linear in `w`; `G2` and `n` are arbitrary functions.

**Objects.** `schurLead` is `X0 = -D_a B G0 C D_a` and `schurLinear` is the linear coefficient `X1` of `X(s) = ν D - D B Adj C D`. `schurComparison` is `K0 = mkQ(range B) ∘ diag(a⁻¹) ∘ (ker C).subtype`, the constant Gale comparison. Lean's convention `0⁻¹ = 0` makes `diag(a⁻¹)` the pseudo-inverse supported on the active labels, which is exactly the regular part of `D^{-1}` when the inactive labels have zero Gale rows.

**`schur_second_order_identity`.** For one direction: `X0 D2' X0 - X1 P X1 = n X0` with `P = diag(a⁻¹)` and `D2' = diag(a⁻³ e²)`. The hypothesis on inactive labels `j` (`a j = 0`) is: either `G0 (C e_j) = 0` and `D B G1 (C e_j) = 0`, or every vector of `ker C` has zero `j`-coordinate.

**`schur_polarized_rank_bound`.** In characteristic two, with `n(p+q) - n p - n q ≠ 0`, `rank X0 ≤ 2 rank K0`. Each inactive label must have either an input supported on it (`Pi.single j 1 ∈ range B`) together with a direction where it is active, or a zero coordinate on `ker C` (zero Gale row on the output side). The proof derives the residue conditions of the identity from `h1'`, `h2'` (using linearity of `G1` to pass from directions with `α w j ≠ 0` to all directions), uses `D2'(p+q) = D2' p + D2' q` (Frobenius, `CharTwo.add_sq`), and factors `X1 p P X1 q` through `K0`.

No positivity, completion matrices, or determinants occur. Mixed sides for different inactive labels are allowed.

[Written proof](../../proofs/null_radical_schur_obstruction.pdf)
