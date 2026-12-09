import OctonionRank.LowerBound.PairedQuadricFour
import OctonionRank.LowerBound.PairedQuadricCharTwo

/-! Identities for the Pfaffian of alternating `4 × 4` matrices in characteristic two:
behaviour under congruence, decomposition of matrices with zero Pfaffian into wedges, and
the polar pairing of two wedges as a determinant. -/

namespace OctonionRank

open Module Matrix RegularSide

variable {F : Type*} [Field F]

theorem altPf_add (M N : Matrix (Fin 4) (Fin 4) F) :
    altPf (M + N) = altPf M + altPf N + pfPolar M N := by
  simp only [altPf, pfPolar, Matrix.add_apply]; ring

theorem altPf_smul (c : F) (M : Matrix (Fin 4) (Fin 4) F) : altPf (c • M) = c ^ 2 * altPf M := by
  simp only [altPf, Matrix.smul_apply, smul_eq_mul]; ring

theorem pfPolar_smul_left (c : F) (M N : Matrix (Fin 4) (Fin 4) F) :
    pfPolar (c • M) N = c * pfPolar M N := by
  simp only [pfPolar, Matrix.smul_apply, smul_eq_mul]; ring

theorem pfPolar_comm (M N : Matrix (Fin 4) (Fin 4) F) : pfPolar M N = pfPolar N M := by
  simp only [pfPolar]; ring

/-- Signed Pfaffian over a commutative ring. -/
def pfSigned {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) : R :=
  M 0 1 * M 2 3 - M 0 2 * M 1 3 + M 0 3 * M 1 2

theorem pfSigned_congr_anti {R : Type*} [CommRing R] (Z : Matrix (Fin 4) (Fin 4) R)
    (m01 m02 m03 m12 m13 m23 : R) :
    pfSigned (Z * antiMat m01 m02 m03 m12 m13 m23 * Zᵀ) =
      Z.det * pfSigned (antiMat m01 m02 m03 m12 m13 m23) := by
  rw [det_four_explicit]
  simp only [pfSigned, antiMat, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
  simp
  ring

theorem altPf_eq_pfSigned [CharP F 2] (M : Matrix (Fin 4) (Fin 4) F) : altPf M = pfSigned M := by
  simp only [altPf, pfSigned, CharTwo.sub_eq_add]

theorem alt_eq_antiMat [CharP F 2] {M : Matrix (Fin 4) (Fin 4) F} (hM : IsAltMatrix M) :
    M = antiMat (M 0 1) (M 0 2) (M 0 3) (M 1 2) (M 1 3) (M 2 3) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [antiMat, hM.1, CharTwo.neg_eq] <;> exact hM.2 _ _

/-- The Pfaffian is multiplied by the determinant under congruence. -/
theorem altPf_congr [CharP F 2] (Z : Matrix (Fin 4) (Fin 4) F) {M : Matrix (Fin 4) (Fin 4) F}
    (hM : IsAltMatrix M) : altPf (Z * M * Zᵀ) = Z.det * altPf M := by
  rw [altPf_eq_pfSigned, altPf_eq_pfSigned, alt_eq_antiMat hM]
  exact pfSigned_congr_anti Z _ _ _ _ _ _

theorem pfPolar_congr [CharP F 2] (Z : Matrix (Fin 4) (Fin 4) F) {M N : Matrix (Fin 4) (Fin 4) F}
    (hM : IsAltMatrix M) (hN : IsAltMatrix N) :
    pfPolar (Z * M * Zᵀ) (Z * N * Zᵀ) = Z.det * pfPolar M N := by
  have hMN : IsAltMatrix (M + N) := ⟨fun i => by simp [hM.1 i, hN.1 i],
    fun i j => by simp [hM.2 i j, hN.2 i j]⟩
  have h1 := altPf_congr Z hMN
  rw [Matrix.mul_add, Matrix.add_mul, altPf_add, altPf_add, altPf_congr Z hM,
    altPf_congr Z hN] at h1
  linear_combination h1

set_option maxHeartbeats 3000000 in
theorem antiMat_wedge_columns [CharP F 2] (m01 m02 m03 m12 m13 m23 : F)
    (hpf : m01 * m23 + m02 * m13 + m03 * m12 = 0) (i j : Fin 4) :
    antiMat m01 m02 m03 m12 m13 m23 i j • antiMat m01 m02 m03 m12 m13 m23 =
      RegularSide.polarPart (dyadMatrix (fun k => antiMat m01 m02 m03 m12 m13 m23 k i)
        (fun k => antiMat m01 m02 m03 m12 m13 m23 k j)) := by
  ext k l
  simp only [Matrix.smul_apply, smul_eq_mul, polarPart_dyadMatrix]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp [antiMat] <;>
    first | char2_ring | linear_combination (norm := char2_ring) hpf

/-- A matrix with zero Pfaffian is a multiple of the wedge of any two of its columns. -/
theorem alt_wedge_columns [CharP F 2] {M : Matrix (Fin 4) (Fin 4) F} (hM : IsAltMatrix M)
    (hpf : altPf M = 0) (i j : Fin 4) :
    M i j • M = RegularSide.polarPart (dyadMatrix (fun k => M k i) (fun k => M k j)) := by
  have e := alt_eq_antiMat hM
  have h := antiMat_wedge_columns (M 0 1) (M 0 2) (M 0 3) (M 1 2) (M 1 3) (M 2 3) hpf i j
  rw [← e] at h
  exact h

/-- A nonzero alternating matrix with zero Pfaffian is a wedge. -/
theorem exists_wedge_of_altPf_zero [CharP F 2] {M : Matrix (Fin 4) (Fin 4) F} (hM : IsAltMatrix M)
    (hpf : altPf M = 0) (hne : M ≠ 0) :
    ∃ a b : Vec 4 F, M = RegularSide.polarPart (dyadMatrix a b) := by
  have hij : ∃ i j, M i j ≠ 0 := by
    by_contra h
    push_neg at h
    exact hne (Matrix.ext fun i j => h i j)
  obtain ⟨i, j, hij⟩ := hij
  refine ⟨(M i j)⁻¹ • fun k => M k i, fun k => M k j, ?_⟩
  have h := alt_wedge_columns hM hpf i j
  have e : RegularSide.polarPart (dyadMatrix ((M i j)⁻¹ • fun k => M k i) fun k => M k j) =
      (M i j)⁻¹ • RegularSide.polarPart (dyadMatrix (fun k => M k i) fun k => M k j) := by
    ext k l; simp [polarPart_dyadMatrix]; ring
  rw [e, ← h, smul_smul, inv_mul_cancel₀ hij, one_smul]

/-- Signed wedge and signed polar pairing. -/
theorem pfPolar_wedge_signed {R : Type*} [CommRing R] (a b c d : Fin 4 → R) :
    let P : Matrix (Fin 4) (Fin 4) R := fun i j => a i * b j - a j * b i
    let Q : Matrix (Fin 4) (Fin 4) R := fun i j => c i * d j - c j * d i
    P 0 1 * Q 2 3 + P 2 3 * Q 0 1 - P 0 2 * Q 1 3 - P 1 3 * Q 0 2 + P 0 3 * Q 1 2 + P 1 2 * Q 0 3 =
      (Matrix.of ![a, b, c, d]).det := by
  intro P Q
  rw [det_four_explicit]
  simp [P, Q]
  ring

/-- The polar pairing of two wedges is the determinant of the four vectors. -/
theorem pfPolar_wedge_det [CharP F 2] (a b c d : Vec 4 F) :
    pfPolar (RegularSide.polarPart (dyadMatrix a b)) (RegularSide.polarPart (dyadMatrix c d)) =
      (Matrix.of ![a, b, c, d]).det := by
  rw [← pfPolar_wedge_signed]
  simp only [pfPolar, polarPart_dyadMatrix, CharTwo.sub_eq_add]

/-- Congruence of a wedge. -/
theorem wedge_congr (Z : Matrix (Fin 4) (Fin 4) F) (a b : Vec 4 F) :
    Z * RegularSide.polarPart (dyadMatrix a b) * Zᵀ =
      RegularSide.polarPart (dyadMatrix (Z.mulVec a) (Z.mulVec b)) := by
  rw [← polarPart_congr, dyadMatrix_congr]

/-- Four vectors with nonzero determinant are sent to the standard basis. -/
theorem exists_unit_of_det_ne_zero (v : Fin 4 → Vec 4 F) (h : (Matrix.of v).det ≠ 0) :
    ∃ Z : Matrix (Fin 4) (Fin 4) F, IsUnit Z ∧ ∀ i, Z.mulVec (v i) = Pi.single i 1 :=
  exists_matrix_to_standard (Matrix.linearIndependent_rows_of_det_ne_zero h)

end OctonionRank
