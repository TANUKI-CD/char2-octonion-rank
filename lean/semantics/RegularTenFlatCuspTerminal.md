# Terminal argument of the common-factor branch (B2)

These modules cover the last step of `six_label_dependence.tex`, written with covectors. They hold
over `[Field F] [CharP F 2] [IsAlgClosed F]`. In dependency order:

1. **`RegularTenFlatCuspPoly`.** Polynomial bookkeeping for the cusp.
   * `cuspPoly κ e = e₀(1+κX) + e₁X² + e₂X³ + e₃X⁴` is a general element of the section space
     `E`.
   * `CuspFrame P` packages the data of `RegularTenFlatCuspidalNormalForm`.
   * `exists_poly`: every covector restricts to a polynomial in `E` along the columns `r`.
   * `rel_poly`: every relation-orthogonal label function equals `lamₜ² Q(τₜ)²` with `Q ∈ E`.
   * `lam_ne_zero` and `poly_eq_zero_of_ten` are the remaining helpers.
2. **`RegularTenFlatCuspSideForm`.** The interface between B1 and B2.
   * `CuspSideForm Q x y a μ` is the cuspidal normal form of one side. It fixes a basis `ξ` of
     the covectors annihilating `a` and a covector `χ` with `χ·a = 1`. It requires
     * `(ξᵢ·x)(ξⱼ·y) = lam² gᵢgⱼ` with `g = (C, X²C, U)`;
     * `(ξᵢ·x)(χ·y) + (χ·x)(ξᵢ·y) = lam² ℓᵢ²` with `ℓ = (X²h, X³h, L)`;
     * `C = 1+κX+μX²`, `U, L ∈ E`, `deg h ≤ 1`, and `L(0) ≠ 0`.
   * `RegularTenFlatCuspSideForms F` asserts such forms on both sides with a common `μ`.
3. **`RegularTenFlatCuspLink`.** `cusp_link_perp` shows `ξᵢ·ηⱼ = 0` for `i, j < 2`. The plus
   functional `bil A (ξ₀, ξ₁)` equals the minus functional `bil (hodge A) (η₀, η₁)`, since both
   are `∑ α lam² C·X²C`. Testing on `A = ηⱼ ∧ u` together with the determinant identity gives the
   claim.
4. **`RegularTenFlatCuspBasis` and `RegularTenFlatCuspMixed`.**
   * The adapted frame consists of `v = (η₀, η₁, f₀, f₁)` and its dual `θ = (θ₀, θ₁, ξ₀, ξ₁)`.
   * `CuspBasis.mixed` gives the action of Hodge duality on mixed blocks:
     `bil (hodge A) (v p) (v r) = D · bil A (θ p') (θ r')` for complementary index pairs, with
     `D = det v ≠ 0`.
5. **`RegularTenFlatCuspLabel`.**
   * `dual_expand` expands a vector in a frame using the dual frame.
   * `eq_zero_of_killed`: a vector killed by `ξ₀, ξ₁, ξ₂, χ` is zero.
   * `cusp_row`: at every label `(ξ₀·y, ξ₁·y) ∥ (1, τ²)`, provided `x ≠ 0`.
6. **`RegularTenFlatCuspLocal`.** Scalar computations at a single label.
   * `cusp_local_nonzero` treats `C(τ) ≠ 0`. It produces the roots `s, s'` with `ss' = Δ²`,
     `(s+s')C = τ⁴h²`, `F² = C(G²U + A²s)`, and `CL² + τ⁴h²U = 0`.
   * `cusp_local_zero` treats `C(τ) = 0`. It gives `F = 0` or `F = τ²hA`.
7. **`RegularTenFlatCuspTerminal`.** Assembly.
   * The polynomial `F = Q₁₁ + X·Q₀₁` comes from the mixed-block relations.
   * `F` has degree at most 4, because `(X,1)Q(1,X)ᵀ` has degree at most 6 and ten roots.
   * The linear polynomials satisfy `A² = D(a₀+X²a₁)` and `G² = D(e₀+X²e₁)`, and `A·G` has a
     nonzero linear coefficient.
   * The final contradiction is `six_label_polynomial_contradiction`.

Main results:
* `cusp_terminal`: two cuspidal side forms with a common `μ` contradict each other. The proof
  also uses nonzero plus first factors `x` and nonzero minus second factors `y'`.
* `regularTenFlat_no_common_factor_pair_of_sideForms : RegularTenFlatCuspSideForms F →
  RegularTenFlatNoCommonFactorPair F`.
* `regularTenFlat_no_common_factor_pair_of_cusp (hB1 : CuspidalNormalForm → CuspSideForms)
  (hC : CuspidalNormalForm)`.
* `zorn_no_regular_ten_flat_of_no_four_dim_side_of_sideForms (h2) (hS) : ZornNoRegularTenFlat F`.

Hypotheses of these modules, not axioms, each proved elsewhere:
* `RegularTenFlatNoFourDimSide F` (stage 2), proved as `regularTenFlat_no_four_dim_side`
  (`PairedQuadricExclusion.md`);
* `RegularTenFlatCuspidalNormalForm F` (the curve analysis), proved as
  `regularTenFlat_cuspidal_normal_form` (`CuspQuarticUnconditional.md`);
* B1, `RegularTenFlatCuspidalNormalForm F → RegularTenFlatCuspSideForms F`, proved as
  `regularTenFlat_cusp_side_forms` (`CuspSideMain.md`).

[Written proof](../../proofs/six_label_dependence.pdf)
