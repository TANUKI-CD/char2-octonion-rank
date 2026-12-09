# No conic among the diagonal roots of a common-factor side

Module: `CuspBridgeConic` (imports only `CuspSideData`). Over `[Field F] [CharP F 2]`, with
`[IsAlgClosed F]` for the two main theorems. No `sorry`, `admit`, `axiom`, or `native_decide`.
It proves that the projected values `g(rₜ)` lie on no conic (the full projected symmetric span
`span{g(rₜ)g(rₜ)ᵀ} = Sym²(F³)`). The same fact appears for raw cusp data as
`CuspSideData.no_conic` in `CuspSideIndep`.
[Written proof](../../proofs/common_factor_quartic_intersection.pdf)

## Statements

```lean
theorem cuspBridge_alt_coeff [CharP F 2] (s : RegularSide F) {φ : Fin 3 → Vec 4 F}
    (hφ : LinearIndependent F φ) (D : Fin 3 → Fin 3 → F)
    (hD : ∀ t, ∑ i, ∑ j, D i j * (dot (φ i) (s.x t) * dot (φ j) (s.y t)) = 0) (k l : Fin 3) :
    D k l + D l k = 0

theorem side_no_conic_core [CharP F 2] [IsAlgClosed F] (P : RegularPairedData F)
    (s : RegularSide F) {a : Vec 4 F} (γ : Vec 4 F → Vec 4 F)
    (hγ : ∀ φ ψ, dot φ a = 0 → dot ψ a = 0 → ∀ t,
      dot φ (s.x t) * dot ψ (s.y t) = dot (γ φ) (P.r t) * dot (γ ψ) (P.r t))
    (φ : Fin 3 → Vec 4 F) (hφa : ∀ i, dot (φ i) a = 0) (hφ : LinearIndependent F φ) :
    ∀ a₁ b₁ c₁ d₁ e₁ f₁ : F, (∀ t, a₁ * g 0 ^ 2 + b₁ * g 1 ^ 2 + c₁ * g 2 ^ 2 +
        d₁ * (g 0 * g 1) + e₁ * (g 0 * g 2) + f₁ * (g 1 * g 2) = 0) →
      a₁ = 0 ∧ b₁ = 0 ∧ c₁ = 0 ∧ d₁ = 0 ∧ e₁ = 0 ∧ f₁ = 0

theorem side_no_conic [CharP F 2] [IsAlgClosed F] (P : RegularPairedData F) (s : RegularSide F)
    (_hα : s.α = P.α) {a : Vec 4 F} (_ha : a ≠ 0)
    (_hcf : ∀ t, PairIndependent (s.x t) (s.y t) → a ∈ Submodule.span F {s.x t, s.y t})
    (γ ...) (hγ ...) (φ ...) (hφa ...) (hφ ...) : (same conclusion)
```

Here `g i` stands for `dot (γ (φ i)) (P.r t)`. In the Lean source it is written out in full,
so the statement has no `let`. `side_no_conic` is proved by `side_no_conic_core`.

## Meaning

* `s : RegularSide F` is one off-diagonal side: ten labels `t : Fin 10`, projected dyads
  `xₜ ⊗ yₜ`, coefficient covectors `αₜ` on the six-space, and side forms
  `A v = ∑ αₜ(v) xₜ yₜᵀ`. These are alternating, and by `s.onto` every alternating `4 × 4`
  matrix is some `A v`.
* `a` is the common factor. `hγ` is the root factorization produced by `side_roots`
  (`TwoQuadricsPolarRoot`) or `side_root`: for covectors `φ, ψ ⊥ a`, the dyad pairing at label
  `t` equals `(γφ·rₜ)(γψ·rₜ)`, where `rₜ = P.r t` are the common quadratic coordinates. `γ` is an
  arbitrary function. Its linearity is neither assumed nor needed.
* `φ₀, φ₁, φ₂` are three independent covectors annihilating `a`, i.e. a basis of `a^⊥`.
  `gᵢ(t) = γφᵢ·rₜ` is the `i`-th projected coordinate of label `t`.
* The conclusion says that a quadratic form in three variables (six coefficients, monomial
  basis `g₀², g₁², g₂², g₀g₁, g₀g₂, g₁g₂`) vanishing at the ten points `(g₀(t), g₁(t), g₂(t))`
  is zero. Equivalently, the ten symmetric products `g(t)g(t)ᵀ` span `Sym²(F³)`, and the ten
  projected points lie on no conic. "All ten labels" is the quantifier `∀ t : Fin 10`, which
  counts proportional or repeated labels with multiplicity. The relation must hold at each
  label separately; nothing is assumed about distinctness.

## Proof

1. By `hγ`, the relation at label `t` reads `∑ᵢⱼ Dᵢⱼ (φᵢ·xₜ)(φⱼ·yₜ) = 0`, where `D` is upper
   triangular with diagonal `(a₁, b₁, c₁)` and off-diagonal `d₁, e₁, f₁`.
2. `cuspBridge_alt_coeff`: multiply by `αₜ(v)` and sum. This gives
   `∑ Dᵢⱼ bil(A v)(φᵢ, φⱼ) = 0` for every `v` (`RegularSide.bil_A`). Pick dual vectors `z_k`
   with `φᵢ·z_k = δᵢₖ` (`cuspSide_exists_dual`). Choose `v` with `A v = z_k ∧ z_l` (`s.onto`).
   The sum is then `D_kl + D_lk`. So `d₁ = e₁ = f₁ = 0`.
3. Let `wᵢ = √(diagonal coefficient)`, which exists because `F` is algebraically closed. In
   characteristic two, `∑ Dᵢᵢ gᵢ² = (∑ wᵢ gᵢ)²`, so `∑ wᵢ gᵢ(t) = 0` at every label.
4. Fix `k` and put `l = k + 1`. Apply step 2 to the matrix `D'ᵢⱼ = [j = l] wᵢ`. By `hγ` again,
   with `ψ = φ_l ⊥ a`, `∑ᵢ wᵢ (φᵢ·xₜ)(φ_l·yₜ) = (∑ wᵢ gᵢ(t)) g_l(t) = 0`. This gives
   `w_k = D'_kl + D'_lk = 0`, so every diagonal coefficient is `0`.

## Unused hypotheses

The diagonal part reuses the surjectivity argument of step 2, applied with `ψ = φ_l`. This is the same argument that
`CuspSideIndep.g_indep` uses. As a result, the hypotheses `hα : s.α = P.α`, `a ≠ 0`, and the
common-factor hypothesis `hcf` are **not used**. `side_no_conic` keeps them, with an underscore
prefix to silence the unused-variable linter.
`side_no_conic_core` is the stronger statement without them. It also does not use any property
of `P.r` beyond its appearance in `hγ`.
