import OctonionRank.LowerBound.RegularTenFlatCuspBasis

/-! Existence of the adapted frame and the action of Hodge duality on the mixed blocks:
`bil (hodgeAlt A) (v p) (v r) = D · bil A (θ p') (θ r')` for the four index patterns with
`p ∈ {0,1}`, `r ∈ {2,3}`, and `{p', r'}` complementary, where `D = det (v)`. -/

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

theorem det_units_13 [CharP F 2] (α β : Vec 4 F) :
    (Matrix.of ![α, β, Pi.single 1 1, Pi.single 3 1]).det = α 0 * β 2 + α 2 * β 0 := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix_apply, Matrix.of_apply,
    Fin.sum_univ_zero]
  simp [Fin.succAbove, Fin.lt_def, CharTwo.neg_eq, CharTwo.sub_eq_add]

theorem det_units_03 [CharP F 2] (α β : Vec 4 F) :
    (Matrix.of ![α, β, Pi.single 0 1, Pi.single 3 1]).det = α 1 * β 2 + α 2 * β 1 := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix_apply, Matrix.of_apply,
    Fin.sum_univ_zero]
  simp [Fin.succAbove, Fin.lt_def, CharTwo.neg_eq, CharTwo.sub_eq_add]

theorem det_units_12 [CharP F 2] (α β : Vec 4 F) :
    (Matrix.of ![α, β, Pi.single 1 1, Pi.single 2 1]).det = α 0 * β 3 + α 3 * β 0 := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix_apply, Matrix.of_apply,
    Fin.sum_univ_zero]
  simp [Fin.succAbove, Fin.lt_def, CharTwo.neg_eq, CharTwo.sub_eq_add]

theorem det_units_02 [CharP F 2] (α β : Vec 4 F) :
    (Matrix.of ![α, β, Pi.single 0 1, Pi.single 2 1]).det = α 1 * β 3 + α 3 * β 1 := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix_apply, Matrix.of_apply,
    Fin.sum_univ_zero]
  simp [Fin.succAbove, Fin.lt_def, CharTwo.neg_eq, CharTwo.sub_eq_add]

namespace CuspBasis

variable {ξ : Fin 3 → Vec 4 F} {η₀ η₁ : Vec 4 F} (B : CuspBasis ξ η₀ η₁)

/-- The frame determinant. -/
noncomputable def D : F := (Matrix.of B.v).det

/-- Factorization of a determinant with two frame rows. -/
theorem det_frame_rows (u u' : Vec 4 F) (p r : Fin 4) :
    (Matrix.of ![u, u', B.v p, B.v r]).det =
      (Matrix.of ![fun k => dot (B.θ k) u, fun k => dot (B.θ k) u', Pi.single p 1,
        Pi.single r 1]).det * B.D := by
  rw [D, ← Matrix.det_mul]
  congr 1
  ext i j
  have hu := congrFun (B.expand u) j
  have hu' := congrFun (B.expand u') j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hu hu'
  fin_cases i <;> simp [Matrix.mul_apply, Pi.single_apply, hu, hu']

theorem mixed_wedge [CharP F 2] (u u' : Vec 4 F) (p r p' r' : Fin 4)
    (hdet : ∀ α β : Vec 4 F, (Matrix.of ![α, β, Pi.single p 1, Pi.single r 1]).det =
      α p' * β r' + α r' * β p') :
    bil (hodgeAlt (wedge u u')) (B.v p) (B.v r) = B.D * bil (wedge u u') (B.θ p') (B.θ r') := by
  rw [bil_hodge_wedge_det, det_frame_rows, hdet, bil_wedge]
  simp only [dot_comm' u' (B.θ r'), dot_comm' u (B.θ r')]
  ring

theorem mixed [CharP F 2] {A : Matrix (Fin 4) (Fin 4) F} (hA : IsAltMatrix A) (p r p' r' : Fin 4)
    (hdet : ∀ α β : Vec 4 F, (Matrix.of ![α, β, Pi.single p 1, Pi.single r 1]).det =
      α p' * β r' + α r' * β p') :
    bil (hodgeAlt A) (B.v p) (B.v r) = B.D * bil A (B.θ p') (B.θ r') := by
  rw [alt_eq_wedge_sum hA]
  simp only [hodgeAlt_add, hodgeAlt_smul, bil_add_matrix, bil_smul_matrix,
    B.mixed_wedge _ _ p r p' r' hdet]
  ring

theorem D_ne_zero : B.D ≠ 0 := by
  intro h0
  obtain ⟨c, hc, hvec⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
  apply hc
  have hli := Fintype.linearIndependent_iff.mp B.v_linearIndependent c (by
    funext j
    have := congrFun hvec j
    simpa [Matrix.vecMul, dotProduct, Finset.sum_apply] using this)
  funext i; exact hli i

end CuspBasis

/-- Construction of the adapted frame. -/
theorem exists_cuspBasis {ξ : Fin 3 → Vec 4 F} (hξ : LinearIndependent F ξ) {η₀ η₁ : Vec 4 F}
    (hη : LinearIndependent F ![η₀, η₁]) (h00 : dot (ξ 0) η₀ = 0) (h01 : dot (ξ 0) η₁ = 0)
    (h10 : dot (ξ 1) η₀ = 0) (h11 : dot (ξ 1) η₁ = 0) : Nonempty (CuspBasis ξ η₀ η₁) := by
  obtain ⟨f₀, hf₀⟩ := exists_vec_of_values_n hξ ![1, 0, 0]
  obtain ⟨f₁, hf₁⟩ := exists_vec_of_values_n hξ ![0, 1, 0]
  let v : Fin 4 → Vec 4 F := ![η₀, η₁, f₀, f₁]
  have hv : LinearIndependent F v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have e0 := congrArg (dot (ξ 0)) hc
    have e1 := congrArg (dot (ξ 1)) hc
    rw [dot_sum_smul] at e0 e1
    simp only [Fin.sum_univ_four, v, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at e0 e1
    have g00 := hf₀ 0; have g01 := hf₀ 1; have g10 := hf₁ 0; have g11 := hf₁ 1
    simp at g00 g01 g10 g11
    rw [h00, h01, g00, g10] at e0
    rw [h10, h11, g01, g11] at e1
    have c2 : c 2 = 0 := by simpa [dot] using e0
    have c3 : c 3 = 0 := by simpa [dot] using e1
    have hpair : c 0 • η₀ + c 1 • η₁ = 0 := by
      have := hc
      simp only [Fin.sum_univ_four, v, c2, c3, zero_smul, add_zero] at this
      simpa using this
    have := (LinearIndependent.pair_iff.mp hη) (c 0) (c 1) hpair
    intro i; fin_cases i
    exacts [this.1, this.2, c2, c3]
  obtain ⟨θ₀, hθ₀⟩ := exists_vec_of_values_n hv ![1, 0, 0, 0]
  obtain ⟨θ₁, hθ₁⟩ := exists_vec_of_values_n hv ![0, 1, 0, 0]
  have g20 := hf₀ 2; have g21 := hf₁ 2
  simp at g20 g21
  refine ⟨⟨v, ![θ₀, θ₁, ξ 0, ξ 1], rfl, rfl, rfl, rfl, ?_, g20, g21⟩⟩
  have g00 := hf₀ 0; have g01 := hf₀ 1; have g10 := hf₁ 0; have g11 := hf₁ 1
  simp at g00 g01 g10 g11
  intro i j
  fin_cases i
  · change dot θ₀ (v j) = if (0 : Fin 4) = j then 1 else 0
    rw [dot_comm', hθ₀ j]; fin_cases j <;> simp
  · change dot θ₁ (v j) = if (1 : Fin 4) = j then 1 else 0
    rw [dot_comm', hθ₁ j]; fin_cases j <;> simp
  · change dot (ξ 0) (v j) = if (2 : Fin 4) = j then 1 else 0
    fin_cases j <;> simp [v, h00, h01, g00, g10]
  · change dot (ξ 1) (v j) = if (3 : Fin 4) = j then 1 else 0
    fin_cases j <;> simp [v, h10, h11, g01, g11]

end OctonionRank
