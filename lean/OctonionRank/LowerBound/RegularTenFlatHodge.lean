import OctonionRank.LowerBound.RegularTenFlatStages

/-! Hodge duality on alternating `4 × 4` matrices in characteristic two, which exchanges the
two off-diagonal blocks of left multiplication, and a factorization lemma for linear maps
through a surjection. -/

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

/-- Hodge duality: the coefficient of `eᵢ ∧ eⱼ` becomes that of the complementary bivector. -/
def hodgeAlt (A : Matrix (Fin 4) (Fin 4) F) : Matrix (Fin 4) (Fin 4) F :=
  !![0, A 2 3, A 1 3, A 1 2; A 2 3, 0, A 0 3, A 0 2; A 1 3, A 0 3, 0, A 0 1; A 1 2, A 0 2, A 0 1, 0]

/-- Hodge duality as a linear map. -/
def hodgeLin : Matrix (Fin 4) (Fin 4) F →ₗ[F] Matrix (Fin 4) (Fin 4) F where
  toFun := hodgeAlt
  map_add' A B := by ext i j; fin_cases i <;> fin_cases j <;> simp [hodgeAlt]
  map_smul' c A := by ext i j; fin_cases i <;> fin_cases j <;> simp [hodgeAlt]

theorem hodgeAlt_isAlt (A : Matrix (Fin 4) (Fin 4) F) : IsAltMatrix (hodgeAlt A) :=
  ⟨fun i => by fin_cases i <;> rfl, fun i j => by fin_cases i <;> fin_cases j <;> rfl⟩

theorem hodgeAlt_hodgeAlt {A : Matrix (Fin 4) (Fin 4) F} (hA : IsAltMatrix A) :
    hodgeAlt (hodgeAlt A) = A := by
  apply alt_ext (hodgeAlt_isAlt _) hA <;> simp [hodgeAlt]

theorem zornAltMinus_eq_hodge [CharP F 2] (v : Vec 6 F) : zornAltMinus v = hodgeAlt (zornAltPlus v) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [zornAltMinus, zornAltPlus, hodgeAlt, CharTwo.neg_eq]

theorem zornAltPlus_eq_hodge [CharP F 2] (v : Vec 6 F) : zornAltPlus v = hodgeAlt (zornAltMinus v) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [zornAltMinus, zornAltPlus, hodgeAlt, CharTwo.neg_eq]

/-- A Hodge dual of a wedge with `a` annihilates `a`. -/
theorem hodgeAlt_wedge_mulVec [CharP F 2] (a w : Vec 4 F) :
    (hodgeAlt (RegularSide.polarPart (dyadMatrix a w))).mulVec a = 0 := by
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  funext i
  fin_cases i <;> simp [hodgeAlt, polarPart_dyadMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · linear_combination (a 1 * a 2 * w 3 + a 1 * a 3 * w 2 + a 2 * a 3 * w 1) * h2
  · linear_combination (a 0 * a 2 * w 3 + a 0 * a 3 * w 2 + a 2 * a 3 * w 0) * h2
  · linear_combination (a 0 * a 1 * w 3 + a 0 * a 3 * w 1 + a 1 * a 3 * w 0) * h2
  · linear_combination (a 0 * a 1 * w 2 + a 0 * a 2 * w 1 + a 1 * a 2 * w 0) * h2

/-- A linear map vanishing on the kernel of a surjection factors through it. -/
theorem exists_factor_through {V W U : Type*} [AddCommGroup V] [Module F V] [AddCommGroup W]
    [Module F W] [AddCommGroup U] [Module F U] (f : V →ₗ[F] W) (g : V →ₗ[F] U)
    (hf : Function.Surjective f) (hker : ∀ v, f v = 0 → g v = 0) :
    ∃ h : W →ₗ[F] U, ∀ v, h (f v) = g v := by
  obtain ⟨s, hs⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
  refine ⟨g.comp s, fun v => ?_⟩
  have h1 : f (s (f v) - v) = 0 := by
    rw [map_sub]
    have := LinearMap.congr_fun hs (f v)
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at this
    rw [this, sub_self]
  have := hker _ h1
  rw [map_sub, sub_eq_zero] at this
  exact this

end OctonionRank
