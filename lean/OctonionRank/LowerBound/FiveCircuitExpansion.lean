import OctonionRank.LowerBound.FiveCircuitCorFive

/-! Extraction of Taylor coefficients: a cubic vector polynomial vanishing at every scalar of
an infinite field has zero coefficients. -/

namespace OctonionRank

open Polynomial

set_option linter.unusedSectionVars false

variable {F : Type*} [Field F] [Infinite F]

theorem cubic_scalar_coeffs_zero (a₀ a₁ a₂ a₃ : F)
    (h : ∀ s : F, a₀ + s * a₁ + s ^ 2 * a₂ + s ^ 3 * a₃ = 0) :
    a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 0 := by
  let P : F[X] := C a₀ + C a₁ * X + C a₂ * X ^ 2 + C a₃ * X ^ 3
  have hP : P = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    have : {x | IsRoot P x} = Set.univ := by
      ext s
      simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true, IsRoot.def]
      have := h s
      simp only [P, eval_add, eval_mul, eval_C, eval_X, eval_pow]
      linear_combination this
    rw [this]
    exact Set.infinite_univ
  have c0 := congrArg (fun p => Polynomial.coeff p 0) hP
  have c1 := congrArg (fun p => Polynomial.coeff p 1) hP
  have c2 := congrArg (fun p => Polynomial.coeff p 2) hP
  have c3 := congrArg (fun p => Polynomial.coeff p 3) hP
  simp only [P, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X, coeff_zero] at c0 c1 c2 c3
  norm_num at c0 c1 c2 c3
  exact ⟨c0, c1, c2, c3⟩

theorem cubic_vector_coeffs_zero {n : ℕ} (c₀ c₁ c₂ c₃ : Vec n F)
    (h : ∀ s : F, c₀ + s • c₁ + s ^ 2 • c₂ + s ^ 3 • c₃ = 0) :
    c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 := by
  have hcoord : ∀ j, c₀ j = 0 ∧ c₁ j = 0 ∧ c₂ j = 0 ∧ c₃ j = 0 := by
    intro j
    apply cubic_scalar_coeffs_zero
    intro s
    have := congrFun (h s) j
    simpa using this
  refine ⟨funext fun j => (hcoord j).1, funext fun j => (hcoord j).2.1,
    funext fun j => (hcoord j).2.2.1, funext fun j => (hcoord j).2.2.2⟩

end OctonionRank
