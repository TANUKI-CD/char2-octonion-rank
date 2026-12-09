import OctonionRank.LowerBound.CuspSideData

/-! Diagonal and polar roots of a side with a common factor: square-root forms of the projected
dyads.  For a side `s` with common factor `a` there are linear
forms `γ φ` (for `φ ⊥ a`) with `(φ·xₜ)(ψ·yₜ) = (γφ·rₜ)(γψ·rₜ)`, and for a fixed covector `χ` linear
forms `ℓ φ` with `(χ·xₜ)(φ·yₜ) + (φ·xₜ)(χ·yₜ) = (ℓφ·rₜ)²`.  The polar values are proportional to the
diagonal roots: `(ℓφ·rₜ)² (γψ·rₜ) = (ℓψ·rₜ)² (γφ·rₜ)` for `φ, ψ ⊥ a`. -/

namespace OctonionRank

open Module

variable {F : Type*} [Field F] [CharP F 2] [IsAlgClosed F]

omit [IsAlgClosed F] in
/-- Pointwise algebra of the proportionality of polar and diagonal roots. -/
theorem polar_diag_prop {X Y p q p' q' g g' : F} (h1 : p * q' = p' * q) (hg : p * q = g ^ 2)
    (hg' : p' * q' = g' ^ 2) : (X * q + p * Y) * g' = (X * q' + p' * Y) * g := by
  apply eq_of_sq_eq_sq_char_two
  linear_combination (Y ^ 2 * p * p' - X ^ 2 * q * q') * h1 - (X * q + p * Y) ^ 2 * hg' +
    (X * q' + p' * Y) ^ 2 * hg

theorem side_roots (P : RegularPairedData F) (s : RegularSide F) (hα : s.α = P.α)
    {a : Vec 4 F} (ha : a ≠ 0)
    (hcf : ∀ t, PairIndependent (s.x t) (s.y t) → a ∈ Submodule.span F {s.x t, s.y t})
    (χ : Vec 4 F) :
    ∃ γ ℓ : Vec 4 F → Vec 4 F,
      (∀ φ ψ : Vec 4 F, dot φ a = 0 → dot ψ a = 0 → ∀ t,
        dot φ (s.x t) * dot ψ (s.y t) = dot (γ φ) (P.r t) * dot (γ ψ) (P.r t)) ∧
      (∀ φ t, dot χ (s.x t) * dot φ (s.y t) + dot φ (s.x t) * dot χ (s.y t) =
        dot (ℓ φ) (P.r t) ^ 2) := by
  choose c hc using fun φ => P.exists_w_coeff _ (cuspSide_diag_rel s hα φ)
  choose e he using fun φ => P.exists_w_coeff _ (cuspSide_polar_rel s hα χ φ)
  have hsqrt : ∀ (z : Vec 4 F) t, dot (vecSqrt z) (P.r t) ^ 2 = dot z (P.w t) := by
    intro z t
    rw [dot_vecSqrt_sq, dot]
    exact Finset.sum_congr rfl fun k _ => by rw [P.r_sq]
  refine ⟨fun φ => vecSqrt (c φ), fun φ => vecSqrt (e φ), fun φ ψ hφ hψ t => ?_, fun φ t => ?_⟩
  · apply eq_of_sq_eq_sq_char_two
    have hsym := commonFactor_symm ha (hcf t) hφ hψ
    calc (dot φ (s.x t) * dot ψ (s.y t)) ^ 2
        = (dot φ (s.x t) * dot φ (s.y t)) * (dot ψ (s.x t) * dot ψ (s.y t)) := by
          rw [pow_two]; nth_rewrite 2 [hsym]; ring
      _ = _ := by rw [hc φ t, hc ψ t, ← hsqrt, ← hsqrt]; ring
  · rw [hsqrt, ← he φ t]

omit [IsAlgClosed F] in
/-- Polar values are proportional to the diagonal roots. -/
theorem side_polar_prop {x y a χ φ ψ : Vec 4 F} {gφ gψ : F} (ha : a ≠ 0)
    (hcf : PairIndependent x y → a ∈ Submodule.span F {x, y}) (hφ : dot φ a = 0)
    (hψ : dot ψ a = 0) (hgφ : dot φ x * dot φ y = gφ ^ 2) (hgψ : dot ψ x * dot ψ y = gψ ^ 2) :
    (dot χ x * dot φ y + dot φ x * dot χ y) * gψ =
      (dot χ x * dot ψ y + dot ψ x * dot χ y) * gφ :=
  polar_diag_prop (commonFactor_symm ha hcf hφ hψ) hgφ hgψ

end OctonionRank
