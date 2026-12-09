# Side-level lemmas for a common-factor side

Module `PairedQuadricCFSide`. [Lean source](../OctonionRank/LowerBound/PairedQuadricCFSide.lean)

Setting: a side `s : RegularSide F` of common-factor type, already normalized by a congruence so
that the common vector is `e₀` (`cf_normalize` in `PairedQuadricSmoothCFMain`). The normalization
is encoded in the premise

`hproj : ∀ t (i j : Fin 3), x_t(i+1) y_t(j+1) = x_t(j+1) y_t(i+1)`,

which says that the projected dyads, the lower 3 × 3 blocks (indices `1, 2, 3`, i.e. modulo
`k e₀`), are symmetric. Since they have rank at most one, they are `g gᵀ`-type matrices determined
by their diagonals.

## Definitions

* `blockFun c D = Σ_{k,l} c_kl D_{k+1,l+1}`: a linear functional reading the lower block.
* `rowFun k μ D = Σ_l μ_l D_{k+1,l+1}`: one row of the lower block against `μ`.

## Statements

* `functional_alt_of_dyads f hf`: a functional vanishing on all ten dyads vanishes on every
  alternating matrix (since every alternating matrix is an evaluation `s.A v`).
* `cf_diag_square_zero hproj μ (h : ∀ t, Σ_k μ_k² x_t(k+1) y_t(k+1) = 0) : μ = 0`.
  * Meaning: the projected diagonals of the ten dyads satisfy no nonzero linear relation. Every
    coefficient is a square over an algebraically closed field, so writing the coefficients as
    `μ_k²` loses nothing.
  * Proof: with `hproj`, the relation factors as `(Σ μ x)(Σ μ y) = 0`, so every `rowFun k μ` kills
    every dyad, hence every alternating matrix. Evaluating on `e_{k+1} ∧ e_{l+1}` gives `μ_l = 0`.
* `cf_conic_false hproj Q g ρ hQ hQg hdiag : False`, where `hQ` says `Q` is not identically zero
  as a quadratic form, `hQg` that `Q(g_t) = 0` for all `t`, and `hdiag` that the projected
  diagonals are `ρ_t g_t^[2]`.
  * Meaning: the projected dyads cannot lie on a conic. In characteristic two a symmetric rank-one
    matrix is determined by its diagonal, so the projected dyads are `ρ_t g_t g_tᵀ`. Then
    `blockFun Q` kills all dyads, hence all alternating matrices, so the off-diagonal part of `Q`
    is alternating and `Q(y) = Σ Q_kk y_k²`. With `μ_k = √Q_kk`, `cf_diag_square_zero` gives
    `μ = 0`, so `Q ≡ 0`, a contradiction.
  * It is used for both the smooth and the cone partner.
* `smooth_cf_final s₁ s₂ hα Y c hY hc hA θP θQ hP hQ : False`. Here `s₂.A v = c · Y hodge(s₁.A v) Yᵀ`
  with `Y` invertible and `c ≠ 0`, and
  `hP : ∀ t, s₁.dyad t 0 1 = blockFun θP (s₂.dyad t)`,
  `hQ : ∀ t, s₁.dyad t 2 3 = blockFun θQ (s₂.dyad t)`.
  * Meaning: the off-diagonal entries of the `P` block and of the `Q` block of the first side's
    dyads cannot both be fixed linear functions of the projected (lower) blocks of the paired
    side.
  * Proof: by linearity the identities hold for all evaluations `A v`. Take `M_k` with
    `Ψ(M_k) = e₀ ∧ e_k` for `k = 1, 2, 3` (Hodge duality is an involution, `hodgeAlt_hodgeAlt`).
    The lower block of `e₀ ∧ e_k` is zero, so `(M_k)₀₁ = (M_k)₂₃ = 0`. Unwinding the Hodge map,
    `f ∧ Y⁻¹e_k` has zero `(2,3)` and `(0,1)` entries, where `f = Y⁻¹e₀`. The row vectors
    `(0, 0, f₃, f₂)` and `(f₁, f₀, 0, 0)` then annihilate all columns of `Y⁻¹`, so `f = 0`,
    contradicting invertibility of `Y`.

## Remark on entries

`smooth_cf_final` is phrased with the off-diagonal entries `D₀₁, D₂₃` of the smooth side's dyads,
not with the square coefficients. On a smooth side the `P` block of a dyad is symmetric of rank one
(`M₀₁ = 0`), so `D₀₁² = D₀₀D₁₁` and `D₀₁` is a linear function of square roots of the diagonal. The
conversion from "`LP` factors through `Λ`" to `hP` is done in `PairedQuadricSmoothCFMain`
(`sqrt_combination`).

[Written proof](../../proofs/regular_pencil_paired_quadrics.pdf) · [Written proof](../../proofs/cone_with_common_factor_exclusion.pdf)
