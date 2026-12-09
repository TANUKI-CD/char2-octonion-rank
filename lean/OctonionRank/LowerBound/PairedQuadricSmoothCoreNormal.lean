import OctonionRank.LowerBound.PairedQuadricSmoothCoreDef

/-! Normalization of `SmoothPairCore`: a change of coordinates in the two planes brings the
twisted transposition to `X ↦ Xᵀ N` with `N` scalar, diagonal with distinct entries, or a
nonscalar Jordan block `σ [[1,1],[0,1]]`. -/

namespace OctonionRank

open Module Matrix

variable {F : Type*} [Field F]

namespace SmoothPairCore

variable (K : SmoothPairCore F)

/-- Change of coordinates in the two planes. -/
noncomputable def transform [CharP F 2] (A B : Matrix (Fin 2) (Fin 2) F) (hA : IsUnit A)
    (hB : IsUnit B) : SmoothPairCore F where
  N := K.N.transform A B hA hB
  G := A * K.G * B⁻¹
  H := (Aᵀ)⁻¹ * K.H * Bᵀ
  hG := (hA.mul K.hG).mul (Matrix.isUnit_nonsing_inv_iff.mpr hB)
  hH := ((Matrix.isUnit_nonsing_inv_iff.mpr (by rwa [Matrix.isUnit_transpose])).mul K.hH).mul
    (by rwa [Matrix.isUnit_transpose])
  D := SmoothNodes.blockLin A B ∘ₗ K.D ∘ₗ SmoothNodes.blockLin A⁻¹ B⁻¹
  r := K.r
  r' := K.r'
  eigen t := by
    have hdA := (Matrix.isUnit_iff_isUnit_det A).mp hA
    have hdB := (Matrix.isUnit_iff_isUnit_det B).mp hB
    have hdAt : IsUnit Aᵀ.det := by rw [Matrix.det_transpose]; exact hdA
    show A * K.D (A⁻¹ * (A * K.N.u t * Bᵀ) * (B⁻¹)ᵀ) * Bᵀ = K.r' t • (A * K.N.u t * Bᵀ) +
      K.r t • (A * K.G * B⁻¹ * (A * K.N.u t * Bᵀ)ᵀ * ((Aᵀ)⁻¹ * K.H * Bᵀ))
    rw [SmoothNodes.block_cancel hA hB, K.eigen t]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    congr 2
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
    simp only [Matrix.mul_assoc]
    rw [Matrix.nonsing_inv_mul_cancel_left _ _ hdB, Matrix.mul_nonsing_inv_cancel_left _ _ hdAt]
  rk1 t i j := by
    have key := K.rk1 t
    show ((SmoothNodes.sqMat A).mulVecLin ∘ₗ K.N.LP ∘ₗ SmoothNodes.blockLin A⁻¹ B⁻¹) (A * K.N.u t * Bᵀ) i *
      ((SmoothNodes.sqMat B).mulVecLin ∘ₗ K.N.LQ ∘ₗ SmoothNodes.blockLin A⁻¹ B⁻¹) (A * K.N.u t * Bᵀ) j =
      (K.r t ^ 2 + K.r t) * (A * K.N.u t * Bᵀ) i j ^ 2
    simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, SmoothNodes.blockLin,
      LinearMap.coe_mk, AddHom.coe_mk, SmoothNodes.block_cancel hA hB]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, SmoothNodes.sqMat, Matrix.map_apply,
      Matrix.mul_apply, Matrix.transpose_apply]
    linear_combination (norm := char2_ring)
      A i 0 ^ 2 * B j 0 ^ 2 * key 0 0 + A i 0 ^ 2 * B j 1 ^ 2 * key 0 1 +
      A i 1 ^ 2 * B j 0 ^ 2 * key 1 0 + A i 1 ^ 2 * B j 1 ^ 2 * key 1 1
  rk2 t := by
    have hdA := (Matrix.isUnit_iff_isUnit_det A).mp hA
    have hdB := (Matrix.isUnit_iff_isUnit_det B).mp hB
    rw [K.rk2 t]
    simp only [Matrix.det_mul, Matrix.det_nonsing_inv, Matrix.det_transpose,
      Ring.inverse_eq_inv']
    field_simp [hdA.ne_zero, hdB.ne_zero]
  spread X := by
    have hdA := (Matrix.isUnit_iff_isUnit_det A).mp hA
    have hdB := (Matrix.isUnit_iff_isUnit_det B).mp hB
    obtain ⟨c, h1, h2⟩ := K.spread (A⁻¹ * X * (B⁻¹)ᵀ)
    refine ⟨c, ?_, ?_⟩
    · show ∑ t, c t • (A * K.N.u t * Bᵀ) = 0
      have : ∑ t, c t • (A * K.N.u t * Bᵀ) = A * (∑ t, c t • K.N.u t) * Bᵀ := by
        simp [Matrix.mul_sum, Matrix.sum_mul]
      rw [this, h1]; simp
    · show ∑ t, (c t * K.r t) • (A * K.N.u t * Bᵀ) = X
      have : ∑ t, (c t * K.r t) • (A * K.N.u t * Bᵀ) =
          A * (∑ t, (c t * K.r t) • K.N.u t) * Bᵀ := by
        simp [Matrix.mul_sum, Matrix.sum_mul]
      rw [this, h2]
      simp only [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdA, Matrix.one_mul]
      rw [Matrix.mul_assoc, ← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hdB,
        Matrix.transpose_one, Matrix.mul_one]

end SmoothPairCore

/-- Normal forms of an invertible `2 × 2` matrix under conjugation. -/
theorem conj_normal_form [IsAlgClosed F] (M : Matrix (Fin 2) (Fin 2) F) (hM : IsUnit M) :
    ∃ P : Matrix (Fin 2) (Fin 2) F, IsUnit P ∧
      ((∃ δ : F, M * P = P * (δ • 1)) ∨
        (∃ t t' : F, t ≠ t' ∧ M * P = P * !![t, 0; 0, t']) ∨
        (∃ σ : F, σ ≠ 0 ∧ M * P = P * !![σ, σ; 0, σ])) := by
  -- upper triangular form
  obtain ⟨P, hP, l, β, μ, hPT⟩ : ∃ P : Matrix (Fin 2) (Fin 2) F, IsUnit P ∧
      ∃ l β μ : F, M * P = P * !![l, β; 0, μ] := by
    by_cases hc : M 1 0 = 0
    · refine ⟨1, isUnit_one, M 0 0, M 0 1, M 1 1, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [hc]
    · obtain ⟨l, hl⟩ := IsAlgClosed.exists_root
        (Polynomial.C (1 : F) * Polynomial.X ^ 2 + Polynomial.C (-(M 0 0 + M 1 1)) * Polynomial.X +
          Polynomial.C (M 0 0 * M 1 1 - M 0 1 * M 1 0))
        (by rw [Polynomial.degree_quadratic one_ne_zero]; norm_num)
      simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_mul, Polynomial.eval_C] at hl
      refine ⟨!![l - M 1 1, 1; M 1 0, 0], ?_, l, 1, M 0 0 + M 1 1 - l, ?_⟩
      · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two_of]
        simpa using hc
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
            first | linear_combination -hl | linear_combination hl | ring
  have hdM := (Matrix.isUnit_iff_isUnit_det M).mp hM
  have hdP := (Matrix.isUnit_iff_isUnit_det P).mp hP
  by_cases hlμ : l = μ
  · subst hlμ
    by_cases hβ : β = 0
    · refine ⟨P, hP, Or.inl ⟨l, ?_⟩⟩
      rw [hPT, hβ]; congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp
    · have hl0 : l ≠ 0 := by
        intro h0
        have := congrArg Matrix.det hPT
        rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_fin_two_of, h0] at this
        simp at this
        rcases this with h | h
        · exact hdM.ne_zero h
        · exact hdP.ne_zero h
      have hQ : IsUnit (!![1, 0; 0, l / β] : Matrix (Fin 2) (Fin 2) F) := by
        rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two_of]
        simp [hl0, hβ]
      refine ⟨P * !![1, 0; 0, l / β], hP.mul hQ, Or.inr (Or.inr ⟨l, hl0, ?_⟩)⟩
      rw [← Matrix.mul_assoc, hPT, Matrix.mul_assoc, Matrix.mul_assoc]
      congr 1
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
        field_simp
  · have hQ : IsUnit (!![1, β; 0, μ - l] : Matrix (Fin 2) (Fin 2) F) := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two_of]
      simpa [sub_eq_zero] using Ne.symm hlμ
    refine ⟨P * !![1, β; 0, μ - l], hP.mul hQ, Or.inr (Or.inl ⟨l, μ, hlμ, ?_⟩)⟩
    rw [← Matrix.mul_assoc, hPT, Matrix.mul_assoc, Matrix.mul_assoc]
    congr 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

end OctonionRank

namespace OctonionRank.SmoothPairCore

open Matrix

variable {F : Type*} [Field F]

/-- Normal form of the core data: `G = 1` and `H` scalar, diagonal with distinct entries, or a
nonscalar Jordan block. -/
theorem exists_normal [CharP F 2] [IsAlgClosed F] (K : SmoothPairCore F) :
    ∃ K' : SmoothPairCore F, K'.G = 1 ∧
      ((∃ δ : F, K'.H = δ • 1) ∨ (∃ t t' : F, t ≠ t' ∧ K'.H = !![t, 0; 0, t']) ∨
        (∃ σ : F, σ ≠ 0 ∧ K'.H = !![σ, σ; 0, σ])) := by
  have hM : IsUnit (K.H * K.Gᵀ) := K.hH.mul (by rw [Matrix.isUnit_transpose]; exact K.hG)
  obtain ⟨P, hP, hN⟩ := conj_normal_form _ hM
  have hA : IsUnit Pᵀ := by rwa [Matrix.isUnit_transpose]
  have hB : IsUnit (Pᵀ * K.G) := hA.mul K.hG
  have hdB := (Matrix.isUnit_iff_isUnit_det _).mp hB
  have hdP := (Matrix.isUnit_iff_isUnit_det _).mp hP
  have hG' : (K.transform Pᵀ (Pᵀ * K.G) hA hB).G = 1 := Matrix.mul_nonsing_inv _ hdB
  have hH' : ∀ N : Matrix (Fin 2) (Fin 2) F, K.H * K.Gᵀ * P = P * N →
      (K.transform Pᵀ (Pᵀ * K.G) hA hB).H = N := by
    intro N hMN
    show (Pᵀᵀ)⁻¹ * K.H * (Pᵀ * K.G)ᵀ = N
    rw [Matrix.transpose_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
    calc _ = P⁻¹ * (K.H * K.Gᵀ * P) := by simp only [Matrix.mul_assoc]
      _ = N := by rw [hMN, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdP, Matrix.one_mul]
  refine ⟨K.transform Pᵀ (Pᵀ * K.G) hA hB, hG', ?_⟩
  rcases hN with ⟨δ, h⟩ | ⟨t, t', htt, h⟩ | ⟨σ, hσ, h⟩
  · exact Or.inl ⟨δ, hH' _ h⟩
  · exact Or.inr (Or.inl ⟨t, t', htt, hH' _ h⟩)
  · exact Or.inr (Or.inr ⟨σ, hσ, hH' _ h⟩)

end OctonionRank.SmoothPairCore
