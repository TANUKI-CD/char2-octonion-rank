# Cuspidal side forms of a common-factor pair

Modules, in dependency order: `CuspSideData`, `CuspSideIndep`, `CuspSidePolar`, `CuspSideWedge`,
`CuspSideParity`, `CuspSideNonzero`, `CuspSideNormal`, `CuspSideShape`, `CuspSideMain`.
They are all over `[Field F] [CharP F 2] [IsAlgClosed F]`. None uses `sorry` or extra axioms.
The axioms of the final theorem are `[propext, Classical.choice, Quot.sound]`.

## Final statement

```lean
theorem regularTenFlat_cusp_side_forms (hC : RegularTenFlatCuspidalNormalForm F) :
    RegularTenFlatCuspSideForms F
```

For both propositions see `RegularTenFlatCuspStatement.md`,
`RegularTenFlatCuspSideForm.lean`, and `RegularTenFlatCuspPoly.lean`. Unfolded, the statement
reads as follows. Take any length-18 decomposition `d`, any `T`, and a canonical regular
ten-label flat `h`. Suppose both sides of `P := regularTenFlatPairedData h` satisfy
`CommonFactor`, and suppose the cusp interface `hC` holds. Then there are:
* a cusp frame `Q : CuspFrame P`, which is exactly the data `c, κ, τ, lam` that `hC` returns;
* nonzero vectors `a, b`;
* one scalar `μ`;

such that `CuspSideForm Q P.x P.y a μ` and `CuspSideForm Q P.x' P.y' b μ` hold. Here `a` and `b`
are the common factors from the two `CommonFactor` hypotheses. `μ` is given explicitly as
`cuspMu Q = P₂ / P₀ - κ²`, where `P = cuspP Q = ∏ₜ (X - τₜ)` and `Pᵢ` is its `i`-th
coefficient. So `μ` depends only on the frame, which is why the two sides share it.

A `CuspSideForm Q x y a μ` consists of:
* a basis `ξ₀, ξ₁, ξ₂` of the covectors annihilating `a`, and a covector `χ` with `χ · a = 1`;
* `eU, eL : F⁴` and `h : F[X]` with `natDegree h ≤ 1` and `eL 0 ≠ 0`, i.e. `L(0) ≠ 0`.

For every label `t` and all `i, j`, it requires

`(ξᵢ·xₜ)(ξⱼ·yₜ) = lamₜ² gᵢ(τₜ) gⱼ(τₜ)` and
`(ξᵢ·xₜ)(χ·yₜ) + (χ·xₜ)(ξᵢ·yₜ) = lamₜ² ℓᵢ(τₜ)²`,

where `g = (C, X²C, U)`, `ℓ = (X²h, X³h, L)`, `C = 1 + κX + μX²`, `U = cuspPoly κ eU`, and
`L = cuspPoly κ eL`.

The statement gives the form `ℓ = (X²h, X³h, L)` on both sides, with `C` and `μ` explicit. It does not prove
`κ ≠ 0`, and it does not use it.
Distinctness of the `τₜ` and the absence of the cusp (`τₜ ≠ 0`) are hypotheses, coming from the
interface `RegularTenFlatCuspidalNormalForm`.
[Written proof](../../proofs/common_factor_quartic_intersection.pdf)

## Per-side theorem

`cuspSide_exists_form Q s hα ha hcf h3 : Nonempty (CuspSideForm Q s.x s.y a (cuspMu Q))`

This holds for any `RegularSide s` with `s.α = P.α`, a common factor `a ≠ 0` (`hcf`, in the same
form as in `CommonFactor`), and `finrank s.polarSpan = 3`. Both are exactly the components of
`RegularSide.CommonFactor`. The final theorem applies it to `plusSide` and to `minusSide`.

## The steps

**CuspSideData.** `CuspSideData Q x y a` is the raw form. Its fields are a basis `ξ` of `a^⊥`, a
covector `χ` with `χ·a = 1`, and coefficient vectors `e i, d i` with `gᵢ = cuspPoly κ (e i)` and
`ℓᵢ = cuspPoly κ (d i)`. It satisfies the same `gram` and `polar` identities, but `g` and `ℓ`
are arbitrary cuspidal sections.
* `exists_cuspSideData` builds the raw form. It takes `ξⱼ = perpVec a i₀ _`.
  * The diagonal function `t ↦ (φ·x)(φ·y)` is relation-orthogonal (`bil_alt_self`).
  * The polar function is relation-orthogonal, because alternating forms are symmetric in
    characteristic two.
  * So both are `lam² Q(τ)²` by `CuspFrame.rel_poly`.
  * The off-diagonal gram entries follow from `commonFactor_symm` and injectivity of squaring.
* `change M N` changes the basis to `ξ'ᵢ = ∑ₖ Mᵢₖ ξₖ`, for `M` with independent rows and an
  entrywise square root `N`. The new data are `e' = M e` and `d' = N d`. So `g` is linear in
  `ξ` and `ℓ` is Frobenius-semilinear.

**CuspSideIndep.**
* `alt_coeff`: let `D` be a coefficient matrix with `∑ Dᵢⱼ bil(A v)(ξᵢ, ξⱼ) = 0` for every `v`.
  Then `D` is alternating off the diagonal: `Dₖₗ + Dₗₖ = 0`. The proof tests against
  `A v = wedge zₖ zₗ`, where `zₖ` are dual vectors.
* `g_indep`: the `gᵢ` are linearly independent.
* `no_conic`: let `∑ Dᵢⱼ gᵢ gⱼ = 0` as polynomials. Then the quadratic form
  `∑ Dᵢⱼ uᵢ uⱼ` vanishes. Equivalently, the projected dyads span all symmetric
  matrices.

**CuspSidePolar.**
* `l_indep`: the `ℓᵢ` are independent.
  Proof: suppose `∑ cᵢ ℓᵢ = 0` and put `φ = ∑ cᵢ² ξᵢ`. Then `φ` has zero polar pairing with `χ`
  at every label. Every polar part `xₜ ∧ yₜ` equals `a ∧ uₜ` (`starVanish_iff`), and the
  pairing with `(φ, χ)` gives `φ·uₜ = 0`. So the polar span lies in `a ∧ φ^⊥`, which has
  dimension at most 2 (`cuspSide_finrank_wedge_perp`). This contradicts `finrank = 3`.

**CuspSideWedge.**
* `cuspWedge G L = G × L^[2]`. Signs are irrelevant in characteristic two.
* `cuspSide_point_wedge`: at each label the wedge vanishes:
  `g(rᵢ) ∧ ℓ(rᵢ)^[2] = 0`. The case `g(rₜ) = 0` is included.
* `cuspP` is monic of degree 10, and its constant coefficient is nonzero because `τₜ ≠ 0`.
* `exists_residual`: the wedge equals `P·R` with `deg R ≤ 2`.
* `residual_contract_L` and `residual_contract_G` give `∑ ℓₖ² Rₖ = 0` and `∑ gₖ Rₖ = 0`.

**CuspSideParity.**
* In characteristic two, `p² = expand 2 (Frobenius p)`.
* Odd coefficients then give `residual_coeff_one`: the linear coefficients of `R` vanish.

**CuspSideNonzero.**
* `wedge_ne_zero`: the wedge is not identically zero. Split `gᵢ = Evᵢ(X²) + X·Odᵢ(X²)` with
  `ℓⱼ² = Mⱼ(X²)`. Identical vanishing gives `Ev ∧ M = Od ∧ M = 0`, hence `Ev ∧ Od = 0`.
  * If some `Odₘ ≠ 0`: a nonzero `c` with `∑ cᵢ Odᵢ = 0` exists, because the `Odᵢ` lie in a
    two-dimensional space. This `c` also kills `Ev`, contradicting `g_indep`.
  * Otherwise the `gᵢ` span `⟨1, X², X⁴⟩`, and `1·X⁴ = (X²)²` is a conic relation. Evaluated
    at the vector of `X²`-coefficients, it contradicts `no_conic`.

**CuspSideNormal.**
* `R = r₀ + X² r₂`. The vectors `r₂, r₀` are independent, for otherwise `R = 0` by `l_indep`
  (`sq_comb_zero`).
* Complete them to a basis by a standard vector (`cuspSide_exists_completion`) and change
  basis. The two contractions become `g₁ = X² g₀` and `ℓ₁ = X ℓ₀`.
* `exists_normal`: in the new basis the residual is `(X²ρ, ρ, 0)` with `deg(X²ρ) ≤ 2`. So `ρ`
  is a constant `γ`, and `γ ≠ 0` by `wedge_ne_zero`. This gives
  `g₂ ℓ₀² + g₀ ℓ₂² = γ P`.

**CuspSideShape.**
* Coefficient comparison gives `g₀ = e₀₀ B + e₀₁ X²` and `ℓ₀ = X²h` with `deg h ≤ 1`.
* The coefficients of degree 0 and 2 of the last identity give:
  * `e₀₀ ℓ₂(0)² = γ P₀`;
  * `ℓ₂(0)² (κ² e₀₀ + e₀₁) = γ P₂`.
* Hence `e₀₀ ≠ 0`, `ℓ₂(0) ≠ 0`, and `e₀₁ / e₀₀ = cuspMu Q`.
* `normal_toForm` scales `ξ₀, ξ₁` by `1/e₀₀`. `toForm` then repackages the data as a
  `CuspSideForm`.

## Remarks
* `τₜ ≠ 0` is part of the interface, and `κ` stays arbitrary.
* Every step is proved by explicit polynomial identities in `F[X]` and linear algebra on `F³`
  and `F⁴`. This includes surjectivity of `ℓ`, the full symmetric span, the nonvanishing of the
  wedge, and the normalization.
