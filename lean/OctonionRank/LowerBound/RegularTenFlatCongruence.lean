import OctonionRank.LowerBound.RegularTenFlatDims
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Change of basis on the four-dimensional factor space of one side. Congruence by an
invertible matrix sends dyads to dyads and alternating matrices onto alternating
matrices, so it transports all side hypotheses. -/

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

theorem isAlt_congr [CharP F 2] (Z : Matrix (Fin 4) (Fin 4) F) {M : Matrix (Fin 4) (Fin 4) F}
    (hM : IsAltMatrix M) : IsAltMatrix (Z * M * Z.transpose) := by
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  refine ⟨fun i => ?_, fun i j => ?_⟩
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
    rw [hM.1 0, hM.1 1, hM.1 2, hM.1 3, hM.2 1 0, hM.2 2 0, hM.2 3 0, hM.2 2 1, hM.2 3 1,
      hM.2 3 2]
    linear_combination (Z i 0 * Z i 1 * M 0 1 + Z i 0 * Z i 2 * M 0 2 + Z i 0 * Z i 3 * M 0 3 +
      Z i 1 * Z i 2 * M 1 2 + Z i 1 * Z i 3 * M 1 3 + Z i 2 * Z i 3 * M 2 3) * h2
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
    rw [hM.2 1 0, hM.2 2 0, hM.2 3 0, hM.2 2 1, hM.2 3 1, hM.2 3 2]
    ring

theorem dyadMatrix_congr (Z : Matrix (Fin 4) (Fin 4) F) (u v : Vec 4 F) :
    dyadMatrix (Z.mulVec u) (Z.mulVec v) = Z * dyadMatrix u v * Z.transpose := by
  ext i j
  simp only [dyadMatrix, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

theorem polarPart_congr (Z M : Matrix (Fin 4) (Fin 4) F) :
    RegularSide.polarPart (Z * M * Z.transpose) = Z * RegularSide.polarPart M * Z.transpose := by
  change Z * M * Z.transpose + (Z * M * Z.transpose).transpose =
    Z * (M + M.transpose) * Z.transpose
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_add,
    Matrix.add_mul]
  simp only [Matrix.mul_assoc]

namespace RegularSide

variable (s : RegularSide F)

theorem A_eq_sum (v : Vec 6 F) : s.A v = ∑ t, dot (s.α t) v • s.dyad t := by
  ext i j
  rw [← s.sum]
  simp [dyad, Matrix.sum_apply, mul_assoc]

/-- The side transported by congruence with an invertible matrix. -/
noncomputable def congr [CharP F 2] (Z : Matrix (Fin 4) (Fin 4) F) (hZ : IsUnit Z) :
    RegularSide F where
  α := s.α
  x t := Z.mulVec (s.x t)
  y t := Z.mulVec (s.y t)
  A v := Z * s.A v * Z.transpose
  sum v i j := by
    rw [s.A_eq_sum, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro t _
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, mul_assoc]
    congr 1
    exact (congrFun (congrFun (dyadMatrix_congr Z (s.x t) (s.y t)) i) j)
  alt v := isAlt_congr Z (s.alt v)
  onto N hN := by
    obtain ⟨v, hv⟩ := s.onto (Z⁻¹ * N * (Z⁻¹).transpose) (isAlt_congr _ hN)
    refine ⟨v, ?_⟩
    rw [hv, Matrix.transpose_nonsing_inv, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det Z).mp hZ), Matrix.one_mul,
      Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (by
        rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det Z).mp hZ), Matrix.mul_one]
  six := s.six

theorem congr_dyad [CharP F 2] (Z : Matrix (Fin 4) (Fin 4) F) (hZ : IsUnit Z) (t : Fin 10) :
    (s.congr Z hZ).dyad t = Z * s.dyad t * Z.transpose :=
  dyadMatrix_congr Z (s.x t) (s.y t)

theorem congr_linearIndependent [CharP F 2] (Z : Matrix (Fin 4) (Fin 4) F) (hZ : IsUnit Z)
    (h : LinearIndependent F (s.congr Z hZ).dyad) : LinearIndependent F s.dyad := by
  let L : Matrix (Fin 4) (Fin 4) F →ₗ[F] Matrix (Fin 4) (Fin 4) F :=
    { toFun := fun M => Z * M * Z.transpose
      map_add' := fun M N => by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c M => by simp }
  have hEq : (s.congr Z hZ).dyad = L ∘ s.dyad := funext (s.congr_dyad Z hZ)
  rw [hEq] at h
  exact h.of_comp

theorem congr_x_ne_zero [CharP F 2] (Z : Matrix (Fin 4) (Fin 4) F) (hZ : IsUnit Z)
    (hx : ∀ t, s.x t ≠ 0) (t : Fin 10) : (s.congr Z hZ).x t ≠ 0 := by
  intro h
  apply hx t
  have := congrArg (Z⁻¹).mulVec h
  change Z⁻¹.mulVec (Z.mulVec (s.x t)) = _ at this
  rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det Z).mp hZ),
    Matrix.one_mulVec, Matrix.mulVec_zero] at this

theorem congr_y_ne_zero [CharP F 2] (Z : Matrix (Fin 4) (Fin 4) F) (hZ : IsUnit Z)
    (hy : ∀ t, s.y t ≠ 0) (t : Fin 10) : (s.congr Z hZ).y t ≠ 0 := by
  intro h
  apply hy t
  have := congrArg (Z⁻¹).mulVec h
  change Z⁻¹.mulVec (Z.mulVec (s.y t)) = _ at this
  rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det Z).mp hZ),
    Matrix.one_mulVec, Matrix.mulVec_zero] at this

end RegularSide

/-- A basis of `F⁴` is sent to the standard basis by an invertible matrix. -/
theorem exists_matrix_to_standard {v : Fin 4 → Vec 4 F} (hv : LinearIndependent F v) :
    ∃ Z : Matrix (Fin 4) (Fin 4) F, IsUnit Z ∧ ∀ i, Z.mulVec (v i) = Pi.single i 1 := by
  let C : Matrix (Fin 4) (Fin 4) F := Matrix.of fun i j => v j i
  have hcol : C.col = v := by funext j i; rfl
  have hC : IsUnit C := by
    rw [← Matrix.linearIndependent_col_iff_isUnit, hcol]; exact hv
  refine ⟨C⁻¹, (Matrix.isUnit_nonsing_inv_iff).mpr hC, fun i => ?_⟩
  have : v i = C.mulVec (Pi.single i 1) := by rw [Matrix.mulVec_single_one, hcol]
  rw [this, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det C).mp hC),
    Matrix.one_mulVec]

end OctonionRank
