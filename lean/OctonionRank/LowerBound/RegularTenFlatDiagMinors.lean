import OctonionRank.LowerBound.RegularTenFlatTwoQuadrics

/-! The cube-face minors of a diagonal block.  The off-diagonal entries
`(p₁ᵢ · xₜ)(q₁ⱼ · y'ₜ)` are relation-orthogonal, hence squares `(ℓᵢⱼ · rₜ)²` of linear forms in
the square-root columns, and the six face minors `ℓᵢⱼ ℓₖₗ + ℓᵢₗ ℓₖⱼ` vanish at every column. -/

namespace OctonionRank

open Module

variable {F : Type*} [Field F] [CharP F 2] [IsAlgClosed F]

/-- The off-diagonal entries of the first diagonal block are squares of linear forms in `r`. -/
theorem diag_entry_forms (P : RegularPairedData F) (D : RegularDiagonalFrames P) :
    ∃ ℓ : Fin 4 → Fin 4 → Vec 4 F, ∀ i j, i ≠ j → ∀ t,
      dot (P.x t) (D.p₁ i) * dot (P.y' t) (D.q₁ j) = dot (ℓ i j) (P.r t) ^ 2 := by
  have hex : ∀ i j, ∃ l : Vec 4 F, i ≠ j → ∀ t,
      dot (P.x t) (D.p₁ i) * dot (P.y' t) (D.q₁ j) = dot l (P.r t) ^ 2 := by
    intro i j
    by_cases hij : i = j
    · exact ⟨0, fun h => absurd hij h⟩
    · obtain ⟨c, hc⟩ := P.exists_w_coeff (fun t => dot (P.x t) (D.p₁ i) * dot (P.y' t) (D.q₁ j))
        (fun v => by
          rw [← D.diag₁ i j hij v]
          exact Finset.sum_congr rfl fun _ _ => by ring)
      refine ⟨vecSqrt c, fun _ t => ?_⟩
      rw [hc t, dot_vecSqrt_sq, dot]
      exact Finset.sum_congr rfl fun k _ => by rw [P.r_sq]
  choose ℓ hℓ using hex
  exact ⟨ℓ, fun i j hij t => hℓ i j hij t⟩

/-- The cube-face minors vanish at every square-root column. -/
theorem diag_face_minor (P : RegularPairedData F) (D : RegularDiagonalFrames P)
    (ℓ : Fin 4 → Fin 4 → Vec 4 F)
    (hℓ : ∀ i j, i ≠ j → ∀ t,
      dot (P.x t) (D.p₁ i) * dot (P.y' t) (D.q₁ j) = dot (ℓ i j) (P.r t) ^ 2)
    {i j k l : Fin 4} (hij : i ≠ j) (hkl : k ≠ l) (hil : i ≠ l) (hkj : k ≠ j) (t : Fin 10) :
    dot (ℓ i j) (P.r t) * dot (ℓ k l) (P.r t) = dot (ℓ i l) (P.r t) * dot (ℓ k j) (P.r t) := by
  apply eq_of_sq_eq_sq_char_two
  rw [mul_pow, mul_pow, ← hℓ i j hij, ← hℓ k l hkl, ← hℓ i l hil, ← hℓ k j hkj]
  ring

end OctonionRank
