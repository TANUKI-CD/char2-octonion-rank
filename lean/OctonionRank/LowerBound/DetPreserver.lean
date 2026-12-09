import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

namespace OctonionRank

open Matrix

variable {F : Type*} [Field F]

/-- The conclusion of the determinant-similitude theorem: `f` is a two-sided
multiplication by units, possibly after transposition. -/
private def DetSandwich (f : Matrix (Fin 2) (Fin 2) F → Matrix (Fin 2) (Fin 2) F) : Prop :=
  ∃ A B : Matrix (Fin 2) (Fin 2) F, IsUnit A ∧ IsUnit B ∧
    ((∀ X, f X = A * X * B) ∨ (∀ X, f X = A * Xᵀ * B))

/-- The form is stable under multiplying the output by units on both sides. -/
private theorem detSandwich_of_mul {f : Matrix (Fin 2) (Fin 2) F → Matrix (Fin 2) (Fin 2) F}
    {P Q : Matrix (Fin 2) (Fin 2) F} (hP : IsUnit P) (hQ : IsUnit Q)
    (h : DetSandwich (fun X => P * f X * Q)) : DetSandwich f := by
  obtain ⟨u, rfl⟩ := hP
  obtain ⟨v, rfl⟩ := hQ
  obtain ⟨A, B, hA, hB, h⟩ := h
  simp only at h
  unfold DetSandwich
  have key : ∀ X, f X = (↑(u⁻¹) : Matrix (Fin 2) (Fin 2) F) * ((u : Matrix (Fin 2) (Fin 2) F) *
      f X * v) * (↑(v⁻¹) : Matrix (Fin 2) (Fin 2) F) := by
    intro X
    simp [mul_assoc]
  refine ⟨(↑(u⁻¹) : Matrix (Fin 2) (Fin 2) F) * A, B * (↑(v⁻¹) : Matrix (Fin 2) (Fin 2) F), (Units.isUnit _).mul hA, hB.mul (Units.isUnit _), ?_⟩
  rcases h with h | h
  · left
    intro X
    rw [key X, h X]
    simp only [mul_assoc]
  · right
    intro X
    rw [key X, h X]
    simp only [mul_assoc]

/-- Two-sided multiplication of a linear map by fixed matrices. -/
private def detSandwichMap (P Q : Matrix (Fin 2) (Fin 2) F)
    (W : Matrix (Fin 2) (Fin 2) F →ₗ[F] Matrix (Fin 2) (Fin 2) F) :
    Matrix (Fin 2) (Fin 2) F →ₗ[F] Matrix (Fin 2) (Fin 2) F where
  toFun X := P * W X * Q
  map_add' X Y := by simp [mul_add, add_mul]
  map_smul' c X := by simp

private theorem isUnit_fin_two_of_det {M : Matrix (Fin 2) (Fin 2) F} (h : M.det ≠ 0) :
    IsUnit M :=
  (Matrix.isUnit_iff_isUnit_det M).2 (isUnit_iff_ne_zero.2 h)

/-- A rank-one matrix with nonzero corner entry is equivalent to `E₁₁`. -/
private theorem exists_units_corner (m b c d : F) (hm : m ≠ 0) (hdet : m * d = b * c) :
    ∃ P Q : Matrix (Fin 2) (Fin 2) F, IsUnit P ∧ IsUnit Q ∧
      P * !![m, b; c, d] * Q = !![1, 0; 0, 0] := by
  refine ⟨!![1 / m, 0; -c / m, 1], !![1, -b / m; 0, 1], ?_, ?_, ?_⟩
  · apply isUnit_fin_two_of_det
    simp [Matrix.det_fin_two_of, hm]
  · apply isUnit_fin_two_of_det
    simp [Matrix.det_fin_two_of]
  · have hd : d = b * c / m := by field_simp; linear_combination hdet
    subst hd
    simp only [Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring

/-- Every nonzero singular `2 × 2` matrix is equivalent to `E₁₁`. -/
private theorem exists_units_rank_one (M : Matrix (Fin 2) (Fin 2) F) (hM : M ≠ 0)
    (hdet : M.det = 0) : ∃ P Q : Matrix (Fin 2) (Fin 2) F, IsUnit P ∧ IsUnit Q ∧
      P * M * Q = !![1, 0; 0, 0] := by
  rw [Matrix.eta_fin_two M] at hM ⊢
  rw [Matrix.det_fin_two] at hdet
  set a := M 0 0
  set b := M 0 1
  set c := M 1 0
  set d := M 1 1
  have hJ : IsUnit (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) F) := by
    apply isUnit_fin_two_of_det
    simp [Matrix.det_fin_two_of]
  by_cases ha : a ≠ 0
  · exact exists_units_corner a b c d ha (by linear_combination hdet)
  by_cases hb : b ≠ 0
  · obtain ⟨P, Q, hP, hQ, h⟩ := exists_units_corner b a d c hb (by linear_combination -hdet)
    refine ⟨P, !![0, 1; 1, 0] * Q, hP, hJ.mul hQ, ?_⟩
    rw [← h, ← mul_assoc, mul_assoc P, Matrix.mul_fin_two]
    simp
  by_cases hc : c ≠ 0
  · obtain ⟨P, Q, hP, hQ, h⟩ := exists_units_corner c d a b hc (by linear_combination -hdet)
    refine ⟨P * !![0, 1; 1, 0], Q, hP.mul hJ, hQ, ?_⟩
    rw [← h, mul_assoc P, Matrix.mul_fin_two]
    simp
  by_cases hd : d ≠ 0
  · obtain ⟨P, Q, hP, hQ, h⟩ := exists_units_corner d c b a hd (by linear_combination hdet)
    refine ⟨P * !![0, 1; 1, 0], !![0, 1; 1, 0] * Q, hP.mul hJ, hJ.mul hQ, ?_⟩
    rw [← h, mul_assoc P, Matrix.mul_fin_two, ← mul_assoc, mul_assoc P, Matrix.mul_fin_two]
    simp
  push Not at ha hb hc hd
  exact absurd (by rw [ha, hb, hc, hd]; ext i j; fin_cases i <;> fin_cases j <;> rfl) hM

private theorem fin_two_decomp (X : Matrix (Fin 2) (Fin 2) F) :
    X = X 0 0 • !![1, 0; 0, 0] + X 0 1 • !![0, 1; 0, 0] + X 1 0 • !![0, 0; 1, 0] +
      X 1 1 • !![0, 0; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private theorem fin_two_transpose {α : Type*} (X : Matrix (Fin 2) (Fin 2) α) :
    Xᵀ = !![X 0 0, X 1 0; X 0 1, X 1 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The normalized case: the similitude fixes `E₁₁` and `E₂₂`. -/
private theorem detSandwich_of_fix_diag
    (W : Matrix (Fin 2) (Fin 2) F →ₗ[F] Matrix (Fin 2) (Fin 2) F) (ρ : F)
    (hW : ∀ X, (W X).det = ρ * X.det) (h1 : W !![1, 0; 0, 0] = !![1, 0; 0, 0])
    (h2 : W !![0, 0; 0, 1] = !![0, 0; 0, 1]) : DetSandwich W := by
  have hρ : ρ = 1 := by
    have := hW (!![1, 0; 0, 0] + !![0, 0; 0, 1])
    rw [map_add, h1, h2] at this
    simpa [Matrix.det_fin_two] using this.symm
  subst hρ
  set N := W !![0, 1; 0, 0] with hNdef
  set R := W !![0, 0; 1, 0] with hRdef
  have eN := hW !![0, 1; 0, 0]
  have eR := hW !![0, 0; 1, 0]
  have eN1 := hW (!![1, 0; 0, 0] + !![0, 1; 0, 0])
  have eN2 := hW (!![0, 0; 0, 1] + !![0, 1; 0, 0])
  have eR1 := hW (!![1, 0; 0, 0] + !![0, 0; 1, 0])
  have eR2 := hW (!![0, 0; 0, 1] + !![0, 0; 1, 0])
  have eNR := hW (!![0, 1; 0, 0] + !![0, 0; 1, 0])
  simp only [map_add, h1, h2, ← hNdef, ← hRdef] at eN eR eN1 eN2 eR1 eR2 eNR
  simp [Matrix.det_fin_two] at eN eR eN1 eN2 eR1 eR2 eNR
  have hN11 : N 1 1 = 0 := by linear_combination eN1 - eN
  have hN00 : N 0 0 = 0 := by linear_combination eN2 - eN
  have hR11 : R 1 1 = 0 := by linear_combination eR1 - eR
  have hR00 : R 0 0 = 0 := by linear_combination eR2 - eR
  rw [hN11, hN00] at eN
  rw [hR11, hR00] at eR
  rw [hN11, hN00, hR11, hR00] at eNR
  have hpq : N 0 1 * N 1 0 = 0 := by linear_combination -eN
  have hrs : R 0 1 * R 1 0 = 0 := by linear_combination -eR
  have hsum : N 0 1 * R 1 0 + R 0 1 * N 1 0 = 1 := by
    linear_combination -eNR + eN + eR
  have hfX : ∀ X, W X = X 0 0 • !![1, 0; 0, 0] + X 0 1 • N + X 1 0 • R +
      X 1 1 • !![0, 0; 0, 1] := by
    intro X
    conv_lhs => rw [fin_two_decomp X]
    simp only [map_add, map_smul, h1, h2, ← hNdef, ← hRdef]
  unfold DetSandwich
  by_cases hp : N 0 1 = 0
  · rw [hp] at hsum
    have hr : R 0 1 ≠ 0 := by intro h; rw [h] at hsum; simp at hsum
    have hq : N 1 0 ≠ 0 := by intro h; rw [h] at hsum; simp at hsum
    have hs : R 1 0 = 0 := by
      rcases mul_eq_zero.1 hrs with h | h
      · exact absurd h hr
      · exact h
    refine ⟨!![R 0 1, 0; 0, 1], !![N 1 0, 0; 0, 1], isUnit_fin_two_of_det ?_,
      isUnit_fin_two_of_det ?_, Or.inr fun X => ?_⟩
    · simp [Matrix.det_fin_two_of, hr]
    · simp [Matrix.det_fin_two_of, hq]
    · rw [hfX X, eta_fin_two N, eta_fin_two R, fin_two_transpose X]
      simp only [Matrix.mul_fin_two, hN00, hN11, hR00, hR11, hp, hs]
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;>
        first | ring | linear_combination (X 0 0) * hsum | linear_combination (-X 0 0) * hsum
  · have hq : N 1 0 = 0 := by
      rcases mul_eq_zero.1 hpq with h | h
      · exact absurd h hp
      · exact h
    rw [hq] at hsum
    have hs : R 1 0 ≠ 0 := by intro h; rw [h] at hsum; simp at hsum
    have hr : R 0 1 = 0 := by
      rcases mul_eq_zero.1 hrs with h | h
      · exact h
      · exact absurd h hs
    refine ⟨!![N 0 1, 0; 0, 1], !![R 1 0, 0; 0, 1], isUnit_fin_two_of_det ?_,
      isUnit_fin_two_of_det ?_, Or.inl fun X => ?_⟩
    · simp [Matrix.det_fin_two_of, hp]
    · simp [Matrix.det_fin_two_of, hs]
    · rw [hfX X, eta_fin_two N, eta_fin_two R]
      conv_rhs => rw [eta_fin_two X]
      simp only [Matrix.mul_fin_two, hN00, hN11, hR00, hR11, hq, hr]
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;>
        first | ring | linear_combination (X 0 0) * hsum | linear_combination (-X 0 0) * hsum

private theorem detSandwichMap_det {W : Matrix (Fin 2) (Fin 2) F →ₗ[F] Matrix (Fin 2) (Fin 2) F}
    {ρ : F} (hW : ∀ X, (W X).det = ρ * X.det) (P Q : Matrix (Fin 2) (Fin 2) F) (X) :
    (detSandwichMap P Q W X).det = (P.det * Q.det * ρ) * X.det := by
  simp only [detSandwichMap, LinearMap.coe_mk, AddHom.coe_mk, det_mul, hW]
  ring

private theorem det_ne_zero_of_isUnit {P : Matrix (Fin 2) (Fin 2) F} (hP : IsUnit P) :
    P.det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det P).1 hP).ne_zero

/-- The case where the similitude already fixes `E₁₁`. -/
private theorem detSandwich_of_fix_corner
    (W : Matrix (Fin 2) (Fin 2) F →ₗ[F] Matrix (Fin 2) (Fin 2) F) (ρ : F) (hρ : ρ ≠ 0)
    (hW : ∀ X, (W X).det = ρ * X.det) (h1 : W !![1, 0; 0, 0] = !![1, 0; 0, 0]) :
    DetSandwich W := by
  set N := W !![0, 0; 0, 1] with hNdef
  have eN := hW !![0, 0; 0, 1]
  have e1 := hW (!![1, 0; 0, 0] + !![0, 0; 0, 1])
  simp only [map_add, h1, ← hNdef] at eN e1
  simp [Matrix.det_fin_two] at eN e1
  have hn : N 1 1 = ρ := by linear_combination e1 - eN
  rw [hn] at eN
  have hn0 : N 0 0 = N 0 1 * N 1 0 / ρ := by field_simp; linear_combination eN
  let P : Matrix (Fin 2) (Fin 2) F := !![1, -N 0 1 / ρ; 0, 1 / ρ]
  let Q : Matrix (Fin 2) (Fin 2) F := !![1, 0; -N 1 0 / ρ, 1]
  have hP : IsUnit P := isUnit_fin_two_of_det (by simp [P, Matrix.det_fin_two_of, hρ])
  have hQ : IsUnit Q := isUnit_fin_two_of_det (by simp [Q, Matrix.det_fin_two_of])
  apply detSandwich_of_mul hP hQ
  refine detSandwich_of_fix_diag (detSandwichMap P Q W) _ (detSandwichMap_det hW P Q) ?_ ?_
  · simp only [detSandwichMap, LinearMap.coe_mk, AddHom.coe_mk, h1, P, Q, Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · simp only [detSandwichMap, LinearMap.coe_mk, AddHom.coe_mk, ← hNdef]
    rw [eta_fin_two N, hn, hn0]
    simp only [P, Q, Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring

/-- A linear map `W` on `2 × 2` matrices with `det (W X) = ρ * det X` for a nonzero `ρ`
is `X ↦ A * X * B` or `X ↦ A * Xᵀ * B` for invertible `A` and `B`. No hypothesis on
the field is needed. -/
theorem det_similitude_preserver
    (W : Matrix (Fin 2) (Fin 2) F →ₗ[F] Matrix (Fin 2) (Fin 2) F) (ρ : F) (hρ : ρ ≠ 0)
    (hW : ∀ X, (W X).det = ρ * X.det) :
    ∃ A B : Matrix (Fin 2) (Fin 2) F, IsUnit A ∧ IsUnit B ∧
      ((∀ X, W X = A * X * B) ∨ (∀ X, W X = A * Xᵀ * B)) := by
  have hM : W !![1, 0; 0, 0] ≠ 0 := by
    intro h0
    have e := hW (!![1, 0; 0, 0] + !![0, 0; 0, 1])
    rw [map_add, h0, zero_add, hW] at e
    simp [Matrix.det_fin_two] at e
    exact hρ e.symm
  have hdet0 : (W !![1, 0; 0, 0]).det = 0 := by
    rw [hW]
    simp [Matrix.det_fin_two]
  obtain ⟨P, Q, hP, hQ, hPQ⟩ := exists_units_rank_one _ hM hdet0
  have hρ' : P.det * Q.det * ρ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (det_ne_zero_of_isUnit hP) (det_ne_zero_of_isUnit hQ)) hρ
  exact detSandwich_of_mul hP hQ
    (detSandwich_of_fix_corner (detSandwichMap P Q W) _ hρ' (detSandwichMap_det hW P Q) hPQ)

end OctonionRank
