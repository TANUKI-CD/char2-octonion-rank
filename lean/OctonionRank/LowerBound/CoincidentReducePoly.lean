import OctonionRank.LowerBound.CuspQuarticBase
import OctonionRank.LowerBound.TwoQuadricsCoincident

/-! Elementary tools for the coincident-scroll reduction.  A polynomial expression of degree at
most four in `τ` that vanishes for all but finitely many `τ` (in an infinite field) has zero
coefficients; a linear factor that is not identically zero can be cancelled.  The cross product
of three covectors written in a basis `M` is computed from the cross product of their coordinate
vectors (`pair (cross3 (u M) (v M) (w M)) (z M) = det M · pair (cross3 u v w) z`), so the
coincident-scroll condition transfers to coordinates. -/

namespace OctonionRank

open Polynomial Matrix

variable {F : Type*} [Field F]

/-- A quartic expression vanishing off a finite set has zero coefficients. -/
theorem coeffs_zero_of_cofinite [Infinite F] {S : Finset F} {c0 c1 c2 c3 c4 : F}
    (h : ∀ τ ∉ S, c0 + c1 * τ + c2 * τ ^ 2 + c3 * τ ^ 3 + c4 * τ ^ 4 = 0) :
    c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ c4 = 0 := by
  let p : F[X] := C c0 + C c1 * X + C c2 * X ^ 2 + C c3 * X ^ 3 + C c4 * X ^ 4
  have hp : p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.Infinite.mono (s := (↑S : Set F)ᶜ)
    · intro τ hτ
      simp only [Set.mem_ofPred_eq, IsRoot, p, eval_add, eval_mul, eval_C, eval_X, eval_pow]
      exact h τ hτ
    · exact (Finset.finite_toSet S).infinite_compl
  have hc : ∀ n, p.coeff n = 0 := fun n => by rw [hp, coeff_zero]
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  have h3 := hc 3
  have h4 := hc 4
  simp [p, coeff_X, coeff_X_pow] at h0 h1 h2 h3 h4
  exact ⟨h0, h1, h2, h3, h4⟩

/-- A quartic expression vanishing everywhere has zero coefficients. -/
theorem coeffs_zero [Infinite F] {c0 c1 c2 c3 c4 : F}
    (h : ∀ τ, c0 + c1 * τ + c2 * τ ^ 2 + c3 * τ ^ 3 + c4 * τ ^ 4 = 0) :
    c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ c4 = 0 :=
  coeffs_zero_of_cofinite (S := ∅) fun τ _ => h τ

/-- Cancellation of a nonzero linear factor `β + τ α`. -/
theorem lin_cancel [Infinite F] {α β : F} (hab : α ≠ 0 ∨ β ≠ 0) {c0 c1 c2 c3 c4 : F}
    (h : ∀ τ, (β + τ * α) * (c0 + c1 * τ + c2 * τ ^ 2 + c3 * τ ^ 3 + c4 * τ ^ 4) = 0) :
    c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ c4 = 0 := by
  refine coeffs_zero_of_cofinite (S := {-β / α}) fun τ hτ => ?_
  have hne : β + τ * α ≠ 0 := by
    intro h0
    rcases hab with ha | hb
    · apply hτ
      rw [Finset.mem_singleton]
      field_simp
      linear_combination h0
    · have : α = 0 ∨ α ≠ 0 := eq_or_ne α 0
      rcases this with ha | ha
      · rw [ha, mul_zero, add_zero] at h0; exact hb h0
      · apply hτ
        rw [Finset.mem_singleton]
        field_simp
        linear_combination h0
  exact (mul_eq_zero.mp (h τ)).resolve_left hne

/-- The cross product paired with a vector is the determinant of the four rows. -/
theorem pair_cross3_det (u v w z : Fin 4 → F) :
    pair (cross3 u v w) z = (Matrix.of ![u, v, w, z]).det := by
  rw [pair_eq, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [det_fin_three, Matrix.submatrix_apply, Matrix.of_apply]
  simp [Fin.succAbove, cross3]
  ring

theorem of_vecMul (u v w z : Fin 4 → F) (M : Matrix (Fin 4) (Fin 4) F) :
    Matrix.of ![u ᵥ* M, v ᵥ* M, w ᵥ* M, z ᵥ* M] = Matrix.of ![u, v, w, z] * M := by
  ext i j
  fin_cases i <;> simp [Matrix.mul_apply, vecMul, dotProduct]

/-- Coordinates: a vanishing cross product of covectors written in an invertible basis gives a
vanishing cross product of the coordinate vectors. -/
theorem cross3_coords_zero {M : Matrix (Fin 4) (Fin 4) F} (hM : M.det ≠ 0) (u v w : Fin 4 → F)
    (h : cross3 (u ᵥ* M) (v ᵥ* M) (w ᵥ* M) = 0) : cross3 u v w = 0 := by
  funext k
  have e := pair_cross3_det (u ᵥ* M) (v ᵥ* M) (w ᵥ* M) ((Pi.single k (1 : F)) ᵥ* M)
  rw [h, of_vecMul, det_mul, ← pair_cross3_det] at e
  have e' : pair (cross3 u v w) (Pi.single k 1) = 0 := by
    have : pair (0 : Fin 4 → F) ((Pi.single k (1 : F)) ᵥ* M) = 0 := by simp [pair]
    rw [this] at e
    exact (mul_eq_zero.mp e.symm).resolve_right hM
  simpa [pair, Pi.single_apply] using e'

/-- Every covector has coordinates in a basis of four independent covectors. -/
theorem exists_coords {M : Matrix (Fin 4) (Fin 4) F} (hM : M.det ≠ 0) (v : Fin 4 → F) :
    ∃ g : Fin 4 → F, g ᵥ* M = v :=
  ⟨v ᵥ* M⁻¹, by rw [vecMul_vecMul, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hM), vecMul_one]⟩

theorem det_of_indep {u v w z : Vec 4 F} (h : LinearIndependent F ![u, v, w, z]) :
    (Matrix.of ![u, v, w, z]).det ≠ 0 := by
  intro h0
  obtain ⟨c, hc0, hc⟩ := exists_vecMul_eq_zero_iff.mpr h0
  rw [vecMul_of_eq_sum] at hc
  exact hc0 (funext fun i => Fintype.linearIndependent_iff.mp h c hc i)

theorem vecMul_four (g : Fin 4 → F) (u v w z : Vec 4 F) :
    g ᵥ* Matrix.of ![u, v, w, z] = g 0 • u + g 1 • v + g 2 • w + g 3 • z := by
  rw [vecMul_of_eq_sum, Fin.sum_univ_four]
  rfl

theorem dot_lin4 (g0 g1 g2 g3 : F) (u v w z r : Vec 4 F) :
    dot (g0 • u + g1 • v + g2 • w + g3 • z) r =
      g0 * dot u r + g1 * dot v r + g2 * dot w r + g3 * dot z r := by
  simp only [dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

end OctonionRank
