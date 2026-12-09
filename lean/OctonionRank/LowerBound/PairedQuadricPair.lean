import OctonionRank.LowerBound.RegularTenFlatNoSquare
import Mathlib.Tactic.ReduceModChar

/-! Hodge-type pairings of two sides and their transport under congruence. -/

namespace OctonionRank

open Module Matrix

variable {F : Type*} [Field F]

/-- Explicit `4 × 4` determinant. -/
theorem det_four_explicit {R : Type*} [CommRing R] (Z : Matrix (Fin 4) (Fin 4) R) : Z.det =
    Z 0 0 * (Z 1 1 * (Z 2 2 * Z 3 3 - Z 2 3 * Z 3 2) - Z 1 2 * (Z 2 1 * Z 3 3 - Z 2 3 * Z 3 1) +
      Z 1 3 * (Z 2 1 * Z 3 2 - Z 2 2 * Z 3 1)) -
    Z 0 1 * (Z 1 0 * (Z 2 2 * Z 3 3 - Z 2 3 * Z 3 2) - Z 1 2 * (Z 2 0 * Z 3 3 - Z 2 3 * Z 3 0) +
      Z 1 3 * (Z 2 0 * Z 3 2 - Z 2 2 * Z 3 0)) +
    Z 0 2 * (Z 1 0 * (Z 2 1 * Z 3 3 - Z 2 3 * Z 3 1) - Z 1 1 * (Z 2 0 * Z 3 3 - Z 2 3 * Z 3 0) +
      Z 1 3 * (Z 2 0 * Z 3 1 - Z 2 1 * Z 3 0)) -
    Z 0 3 * (Z 1 0 * (Z 2 1 * Z 3 2 - Z 2 2 * Z 3 1) - Z 1 1 * (Z 2 0 * Z 3 2 - Z 2 2 * Z 3 0) +
      Z 1 2 * (Z 2 0 * Z 3 1 - Z 2 1 * Z 3 0)) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.sum_univ_zero]
  simp [Fin.succAbove, Fin.lt_def]
  ring

/-- Signed Hodge duality on antisymmetric matrices over a commutative ring. -/
def hodgeSigned {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) : Matrix (Fin 4) (Fin 4) R :=
  !![0, M 2 3, -M 1 3, M 1 2; -M 2 3, 0, M 0 3, -M 0 2; M 1 3, -M 0 3, 0, M 0 1;
    -M 1 2, M 0 2, -M 0 1, 0]

/-- The antisymmetric matrix with given upper entries. -/
def antiMat {R : Type*} [CommRing R] (m01 m02 m03 m12 m13 m23 : R) : Matrix (Fin 4) (Fin 4) R :=
  !![0, m01, m02, m03; -m01, 0, m12, m13; -m02, -m12, 0, m23; -m03, -m13, -m23, 0]

set_option maxHeartbeats 4000000 in
theorem hodgeSigned_congr_anti {R : Type*} [CommRing R] (Z : Matrix (Fin 4) (Fin 4) R)
    (m01 m02 m03 m12 m13 m23 : R) :
    Zᵀ * hodgeSigned (Z * antiMat m01 m02 m03 m12 m13 m23 * Zᵀ) * Z =
      Z.det • hodgeSigned (antiMat m01 m02 m03 m12 m13 m23) := by
  rw [det_four_explicit]
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, hodgeSigned, antiMat,
    Matrix.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Hodge duality is equivariant for congruence up to the determinant. -/
theorem hodgeAlt_congr [CharP F 2] (Z : Matrix (Fin 4) (Fin 4) F) {M : Matrix (Fin 4) (Fin 4) F}
    (hM : IsAltMatrix M) : Zᵀ * hodgeAlt (Z * M * Zᵀ) * Z = Z.det • hodgeAlt M := by
  have hMa : M = antiMat (M 0 1) (M 0 2) (M 0 3) (M 1 2) (M 1 3) (M 2 3) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [antiMat, hM.1, CharTwo.neg_eq] <;> exact hM.2 _ _
  have hH (N : Matrix (Fin 4) (Fin 4) F) (hN : IsAltMatrix N) : hodgeAlt N = hodgeSigned N := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hodgeAlt, hodgeSigned, CharTwo.neg_eq]
  rw [hH _ (isAlt_congr Z hM), hH _ hM, hMa]
  exact hodgeSigned_congr_anti Z _ _ _ _ _ _

/-- A linear map whose kernel contains that of another factors through it. -/
theorem exists_factor_of_ker_le {V₁ V₂ X : Type*} [AddCommGroup V₁] [Module F V₁]
    [AddCommGroup V₂] [Module F V₂] [AddCommGroup X] [Module F X] (f : V₁ →ₗ[F] V₂)
    (g : V₁ →ₗ[F] X) (hker : ∀ v, f v = 0 → g v = 0) : ∃ h : V₂ →ₗ[F] X, ∀ v, h (f v) = g v := by
  obtain ⟨h₀, hh₀⟩ := exists_factor_through f.rangeRestrict g f.surjective_rangeRestrict
    (fun v hv => hker v (by
      have := congrArg Subtype.val hv
      simpa using this))
  obtain ⟨π, hπ⟩ := (LinearMap.range f).subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (Submodule.injective_subtype _))
  refine ⟨h₀.comp π, fun v => ?_⟩
  have : π (f v) = f.rangeRestrict v := by
    have := LinearMap.congr_fun hπ (f.rangeRestrict v)
    simpa using this
  simp only [LinearMap.comp_apply, this, hh₀]

/-- The Hodge-type map `M ↦ c • Y M Yᵀ*`. -/
def hodgePsi (Y : Matrix (Fin 4) (Fin 4) F) (c : F) (M : Matrix (Fin 4) (Fin 4) F) :
    Matrix (Fin 4) (Fin 4) F :=
  c • (Y * hodgeAlt M * Yᵀ)

namespace RegularSide

/-- Two sides with the same coefficients, paired by Hodge duality up to congruence and a
nonzero scalar. -/
def HodgePaired (s₁ s₂ : RegularSide F) : Prop :=
  (∀ t, s₂.α t = s₁.α t) ∧ ∃ (Y : Matrix (Fin 4) (Fin 4) F) (c : F), IsUnit Y ∧ c ≠ 0 ∧
    ∀ v, s₂.A v = hodgePsi Y c (s₁.A v)

variable {s₁ s₂ : RegularSide F}

theorem hodgePaired_of_hodge (hα : ∀ t, s₂.α t = s₁.α t)
    (hA : ∀ v, s₂.A v = hodgeAlt (s₁.A v)) : HodgePaired s₁ s₂ :=
  ⟨hα, 1, 1, isUnit_one, one_ne_zero, fun v => by simp [hodgePsi, hA]⟩

theorem HodgePaired.congr_right [CharP F 2] (h : HodgePaired s₁ s₂) (Z : Matrix (Fin 4) (Fin 4) F)
    (hZ : IsUnit Z) : HodgePaired s₁ (s₂.congr Z hZ) := by
  obtain ⟨hα, Y, c, hY, hc, hA⟩ := h
  refine ⟨hα, Z * Y, c, hZ.mul hY, hc, fun v => ?_⟩
  change Z * s₂.A v * Zᵀ = _
  rw [hA v]
  simp only [hodgePsi, Matrix.mul_smul, Matrix.smul_mul, Matrix.transpose_mul, Matrix.mul_assoc]

theorem HodgePaired.congr_left [CharP F 2] (h : HodgePaired s₁ s₂) (Z : Matrix (Fin 4) (Fin 4) F)
    (hZ : IsUnit Z) : HodgePaired (s₁.congr Z hZ) s₂ := by
  obtain ⟨hα, Y, c, hY, hc, hA⟩ := h
  have hd : IsUnit Z.det := (Matrix.isUnit_iff_isUnit_det Z).mp hZ
  refine ⟨hα, Y * Zᵀ, c * Z.det⁻¹, hY.mul ((Matrix.isUnit_iff_isUnit_det _).mpr
    (by rw [Matrix.det_transpose]; exact hd)), mul_ne_zero hc (inv_ne_zero hd.ne_zero),
    fun v => ?_⟩
  change s₂.A v = hodgePsi (Y * Zᵀ) (c * Z.det⁻¹) (Z * s₁.A v * Zᵀ)
  rw [hA v]
  have key := hodgeAlt_congr Z (s₁.alt v)
  have e : hodgeAlt (s₁.A v) = Z.det⁻¹ • (Zᵀ * hodgeAlt (Z * s₁.A v * Zᵀ) * Z) := by
    rw [key, smul_smul, inv_mul_cancel₀ hd.ne_zero, one_smul]
  simp only [hodgePsi, e, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.mul_assoc]

theorem HodgePaired.symm [CharP F 2] (h : HodgePaired s₁ s₂) : HodgePaired s₂ s₁ := by
  obtain ⟨hα, Y, c, hY, hc, hA⟩ := h
  have hd : IsUnit Y.det := (Matrix.isUnit_iff_isUnit_det Y).mp hY
  have hdt : IsUnit Yᵀ.det := by rw [Matrix.det_transpose]; exact hd
  refine ⟨fun t => (hα t).symm, Yᵀ, (c * Y.det)⁻¹, (Matrix.isUnit_iff_isUnit_det _).mpr hdt,
    inv_ne_zero (mul_ne_zero hc hd.ne_zero), fun v => ?_⟩
  -- invert the pairing
  have hH : hodgeAlt (s₁.A v) = c⁻¹ • (Y⁻¹ * s₂.A v * (Y⁻¹)ᵀ) := by
    rw [hA v, hodgePsi, Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hc, one_smul,
      Matrix.transpose_nonsing_inv]
    simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hd, Matrix.one_mul]
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdt, Matrix.mul_one]
  have h2alt : IsAltMatrix (s₂.A v) := s₂.alt v
  have key := hodgeAlt_congr Y⁻¹ h2alt
  have hdi : (Y⁻¹).det = Y.det⁻¹ := by rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  have e2 : hodgeAlt (Y⁻¹ * s₂.A v * (Y⁻¹)ᵀ) = Y.det⁻¹ • (Yᵀ * hodgeAlt (s₂.A v) * Y) := by
    have := congrArg (fun N => Yᵀ * N * Y) key
    simp only [Matrix.transpose_nonsing_inv] at this
    simp only [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdt, Matrix.one_mul] at this
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hd, Matrix.mul_one] at this
    rw [Matrix.transpose_nonsing_inv, this, hdi]
    simp [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  have hlin : ∀ (a : F) (N : Matrix (Fin 4) (Fin 4) F), hodgeAlt (a • N) = a • hodgeAlt N :=
    fun a N => map_smul (hodgeLin (F := F)) a N
  calc s₁.A v = hodgeAlt (hodgeAlt (s₁.A v)) := (hodgeAlt_hodgeAlt (s₁.alt v)).symm
    _ = _ := by
      rw [hH, hlin, e2, smul_smul, hodgePsi, Matrix.transpose_transpose, mul_inv]

end RegularSide

end OctonionRank
