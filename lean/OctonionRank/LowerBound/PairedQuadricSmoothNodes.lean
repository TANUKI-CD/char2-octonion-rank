import OctonionRank.LowerBound.PairedQuadricGraphCore
import OctonionRank.LowerBound.PairedQuadricSideNormal

/-! Abstract node data of a smooth side. The ten polar parts of a side whose polar span is the
space `P ∧ Q` of two complementary planes are rank-one `2 × 2` blocks `u t = p ⊗ q`. The
square coefficients of the lifted quadrics are linear maps `LP, LQ` of the block, and splitting
says that `LP (u t)` is proportional to `p^[2]` and `LQ (u t)` to `q^[2]`. We formulate this
with annihilating vectors, which makes it covariant for changes of coordinates in `P` and `Q`. -/

namespace OctonionRank

open Module Matrix Polynomial

variable {F : Type*} [Field F]

/-- The four standard `2 × 2` matrix units. -/
def e2 (i j : Fin 2) : Matrix (Fin 2) (Fin 2) F := Matrix.of fun a b => if a = i ∧ b = j then 1 else 0

theorem mat2_decomp (M : Matrix (Fin 2) (Fin 2) F) :
    M = M 0 0 • e2 0 0 + M 0 1 • e2 0 1 + M 1 0 • e2 1 0 + M 1 1 • e2 1 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [e2]

theorem lin_mat2 {X : Type*} [AddCommGroup X] [Module F X] (L : Matrix (Fin 2) (Fin 2) F →ₗ[F] X)
    (M : Matrix (Fin 2) (Fin 2) F) :
    L M = M 0 0 • L (e2 0 0) + M 0 1 • L (e2 0 1) + M 1 0 • L (e2 1 0) + M 1 1 • L (e2 1 1) := by
  conv_lhs => rw [mat2_decomp M]
  simp only [map_add, map_smul]

/-- Abstract node data of a smooth side. -/
structure SmoothNodes (F : Type*) [Field F] where
  u : Fin 10 → Matrix (Fin 2) (Fin 2) F
  LP : Matrix (Fin 2) (Fin 2) F →ₗ[F] (Fin 2 → F)
  LQ : Matrix (Fin 2) (Fin 2) F →ₗ[F] (Fin 2 → F)
  det_zero : ∀ t, (u t).det = 0
  indep : ∀ S : Finset (Fin 10), S.card ≤ 4 → ∀ c : Fin 10 → F,
    ∑ t ∈ S, c t • u t = 0 → ∀ t ∈ S, c t = 0
  splitP : ∀ t (v : Fin 2 → F), Matrix.vecMul v (u t) = 0 →
    v 0 ^ 2 * LP (u t) 0 + v 1 ^ 2 * LP (u t) 1 = 0
  splitQ : ∀ t (w : Fin 2 → F), (u t).mulVec w = 0 →
    w 0 ^ 2 * LQ (u t) 0 + w 1 ^ 2 * LQ (u t) 1 = 0
  LP_ne : LP ≠ 0
  LQ_ne : LQ ≠ 0

namespace SmoothNodes

variable (N : SmoothNodes F)

theorem u_ne (t : Fin 10) : N.u t ≠ 0 := by
  intro h
  have := N.indep {t} (by simp) (fun _ => 1) (by simp [h]) t (by simp)
  exact one_ne_zero this

/-- Entrywise square of a matrix. -/
def sqMat (A : Matrix (Fin 2) (Fin 2) F) : Matrix (Fin 2) (Fin 2) F := A.map fun a => a ^ 2

/-- Congruence of `2 × 2` blocks as a linear map. -/
def blockLin (A B : Matrix (Fin 2) (Fin 2) F) :
    Matrix (Fin 2) (Fin 2) F →ₗ[F] Matrix (Fin 2) (Fin 2) F where
  toFun M := A * M * Bᵀ
  map_add' M N := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c M := by simp

theorem block_cancel {A B : Matrix (Fin 2) (Fin 2) F} (hA : IsUnit A) (hB : IsUnit B)
    (M : Matrix (Fin 2) (Fin 2) F) : A⁻¹ * (A * M * Bᵀ) * (B⁻¹)ᵀ = M := by
  have hdA := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hdB := (Matrix.isUnit_iff_isUnit_det B).mp hB
  calc A⁻¹ * (A * M * Bᵀ) * (B⁻¹)ᵀ = (A⁻¹ * A) * M * (B⁻¹ * B)ᵀ := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = M := by rw [Matrix.nonsing_inv_mul _ hdA, Matrix.nonsing_inv_mul _ hdB]; simp

/-- Change of coordinates in the two planes. -/
noncomputable def transform [CharP F 2] (A B : Matrix (Fin 2) (Fin 2) F) (hA : IsUnit A)
    (hB : IsUnit B) : SmoothNodes F where
  u t := A * N.u t * Bᵀ
  LP := (sqMat A).mulVecLin ∘ₗ N.LP ∘ₗ blockLin A⁻¹ B⁻¹
  LQ := (sqMat B).mulVecLin ∘ₗ N.LQ ∘ₗ blockLin A⁻¹ B⁻¹
  det_zero t := by simp [Matrix.det_mul, N.det_zero t]
  indep S hS c hc := by
    apply N.indep S hS c
    have h2 := congrArg (blockLin A⁻¹ B⁻¹) hc
    rw [map_sum, map_zero] at h2
    simpa only [map_smul, blockLin, LinearMap.coe_mk, AddHom.coe_mk, block_cancel hA hB] using h2
  splitP t v hv := by
    have hdB := (Matrix.isUnit_iff_isUnit_det B).mp hB
    have hv' : Matrix.vecMul (Matrix.vecMul v A) (N.u t) = 0 := by
      have := congrArg (fun r => Matrix.vecMul r (B⁻¹)ᵀ) hv
      simp only [Matrix.vecMul_vecMul, Matrix.zero_vecMul] at this
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.transpose_mul,
        Matrix.nonsing_inv_mul _ hdB, Matrix.transpose_one, Matrix.mul_one,
        ← Matrix.vecMul_vecMul] at this
      exact this
    have key := N.splitP t _ hv'
    simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, blockLin, LinearMap.coe_mk,
      AddHom.coe_mk, block_cancel hA hB]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, sqMat, Matrix.map_apply,
      Matrix.vecMul] at key ⊢
    linear_combination (norm := char2_ring) key
  splitQ t w hw := by
    have hdA := (Matrix.isUnit_iff_isUnit_det A).mp hA
    have hw' : (N.u t).mulVec (Bᵀ.mulVec w) = 0 := by
      have := congrArg (fun r => A⁻¹.mulVec r) hw
      simp only [Matrix.mulVec_mulVec, Matrix.mulVec_zero] at this
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdA, Matrix.one_mul,
        ← Matrix.mulVec_mulVec] at this
      exact this
    have key := N.splitQ t _ hw'
    simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, blockLin, LinearMap.coe_mk,
      AddHom.coe_mk, block_cancel hA hB]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, sqMat, Matrix.map_apply,
      Matrix.transpose_apply] at key ⊢
    linear_combination (norm := char2_ring) key
  LP_ne h := by
    have hdA := (Matrix.isUnit_iff_isUnit_det (sqMat A)).mp (by
      rw [Matrix.isUnit_iff_isUnit_det]
      have : (sqMat A).det = A.det ^ 2 := by
        simp [sqMat, Matrix.det_fin_two]; char2_ring
      rw [this]; exact ((Matrix.isUnit_iff_isUnit_det A).mp hA).pow 2)
    apply N.LP_ne
    ext M i
    have := LinearMap.congr_fun h (A * M * Bᵀ)
    simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, blockLin, LinearMap.coe_mk,
      AddHom.coe_mk, block_cancel hA hB, LinearMap.zero_apply] at this
    have h2 := congrArg (fun r => (sqMat A)⁻¹.mulVec r) this
    simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdA, Matrix.one_mulVec,
      Matrix.mulVec_zero] at h2
    simp [h2]
  LQ_ne h := by
    have hdB := (Matrix.isUnit_iff_isUnit_det (sqMat B)).mp (by
      rw [Matrix.isUnit_iff_isUnit_det]
      have : (sqMat B).det = B.det ^ 2 := by
        simp [sqMat, Matrix.det_fin_two]; char2_ring
      rw [this]; exact ((Matrix.isUnit_iff_isUnit_det B).mp hB).pow 2)
    apply N.LQ_ne
    ext M i
    have := LinearMap.congr_fun h (A * M * Bᵀ)
    simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, blockLin, LinearMap.coe_mk,
      AddHom.coe_mk, block_cancel hA hB, LinearMap.zero_apply] at this
    have h2 := congrArg (fun r => (sqMat B)⁻¹.mulVec r) this
    simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdB, Matrix.one_mulVec,
      Matrix.mulVec_zero] at h2
    simp [h2]

/-- Cubic coefficients of the `(3,1)` split equation in the chart `p = (1,x)`. -/
noncomputable def phi (j : Fin 2) : F[X] :=
  C (N.LP (e2 0 j) 1) + C (N.LP (e2 1 j) 1) * X + C (N.LP (e2 0 j) 0) * X ^ 2 +
    C (N.LP (e2 1 j) 0) * X ^ 3

/-- Cubic coefficients of the `(1,3)` split equation in the chart `q = (1,y)`. -/
noncomputable def psi (i : Fin 2) : F[X] :=
  C (N.LQ (e2 i 0) 1) + C (N.LQ (e2 i 1) 1) * X + C (N.LQ (e2 i 0) 0) * X ^ 2 +
    C (N.LQ (e2 i 1) 0) * X ^ 3

theorem phi_eval (j : Fin 2) (x : F) : (N.phi j).eval x =
    x ^ 2 * N.LP (e2 0 j + x • e2 1 j) 0 + N.LP (e2 0 j + x • e2 1 j) 1 := by
  simp [phi]; ring

theorem psi_eval (i : Fin 2) (y : F) : (N.psi i).eval y =
    y ^ 2 * N.LQ (e2 i 0 + y • e2 i 1) 0 + N.LQ (e2 i 0 + y • e2 i 1) 1 := by
  simp [psi]; ring

/-- Chart conditions: no node at infinity, and no vertical or horizontal component at
infinity. -/
structure IsChart : Prop where
  corner : ∀ t, N.u t 0 0 ≠ 0
  topP : N.LP (e2 1 0) 0 ≠ 0 ∨ N.LP (e2 1 1) 0 ≠ 0
  topQ : N.LQ (e2 0 1) 0 ≠ 0 ∨ N.LQ (e2 1 1) 0 ≠ 0

/-- The chart matrix sending `(1,c)` to the point at infinity. -/
def chartMat (c : F) : Matrix (Fin 2) (Fin 2) F := !![c, 1; 1, 0]

theorem chartMat_inv [CharP F 2] (c : F) : (chartMat c)⁻¹ = !![0, 1; 1, c] := by
  apply Matrix.inv_eq_left_inv
  ext i j; fin_cases i <;> fin_cases j <;> simp [chartMat] <;> char2_ring

theorem chartMat_isUnit (c : F) : IsUnit (chartMat c) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  simp [chartMat, Matrix.det_fin_two]

theorem phi_coeff (j : Fin 2) : (N.phi j).coeff 0 = N.LP (e2 0 j) 1 ∧
    (N.phi j).coeff 1 = N.LP (e2 1 j) 1 ∧ (N.phi j).coeff 2 = N.LP (e2 0 j) 0 ∧
    (N.phi j).coeff 3 = N.LP (e2 1 j) 0 := by
  simp [phi, coeff_X, coeff_X_pow]

theorem psi_coeff (i : Fin 2) : (N.psi i).coeff 0 = N.LQ (e2 i 0) 1 ∧
    (N.psi i).coeff 1 = N.LQ (e2 i 1) 1 ∧ (N.psi i).coeff 2 = N.LQ (e2 i 0) 0 ∧
    (N.psi i).coeff 3 = N.LQ (e2 i 1) 0 := by
  simp [psi, coeff_X, coeff_X_pow]

theorem phi_ne_zero_somewhere : N.phi 0 ≠ 0 ∨ N.phi 1 ≠ 0 := by
  by_contra h
  push Not at h
  apply N.LP_ne
  have hz (i j k : Fin 2) : N.LP (e2 i j) k = 0 := by
    have hj : N.phi j = 0 := by fin_cases j; exacts [h.1, h.2]
    obtain ⟨h0, h1, h2, h3⟩ := N.phi_coeff j
    rw [hj] at h0 h1 h2 h3
    simp only [coeff_zero] at h0 h1 h2 h3
    fin_cases i <;> fin_cases k <;> simp_all
  ext M k
  rw [lin_mat2 N.LP M]
  simp [hz]

theorem psi_ne_zero_somewhere : N.psi 0 ≠ 0 ∨ N.psi 1 ≠ 0 := by
  by_contra h
  push Not at h
  apply N.LQ_ne
  have hz (i j k : Fin 2) : N.LQ (e2 i j) k = 0 := by
    have hi : N.psi i = 0 := by fin_cases i; exacts [h.1, h.2]
    obtain ⟨h0, h1, h2, h3⟩ := N.psi_coeff i
    rw [hi] at h0 h1 h2 h3
    simp only [coeff_zero] at h0 h1 h2 h3
    fin_cases j <;> fin_cases k <;> simp_all
  ext M k
  rw [lin_mat2 N.LQ M]
  simp [hz]

theorem transform_LP_apply [CharP F 2] (c c' : F) (M : Matrix (Fin 2) (Fin 2) F) (k : Fin 2) :
    (N.transform (chartMat c) (chartMat c') (chartMat_isUnit c) (chartMat_isUnit c')).LP M k =
      (sqMat (chartMat c)).mulVec
        (N.LP (!![0, 1; 1, c] * M * (!![0, 1; 1, c'] : Matrix (Fin 2) (Fin 2) F)ᵀ)) k := by
  simp [transform, blockLin, chartMat_inv]

theorem transform_LQ_apply [CharP F 2] (c c' : F) (M : Matrix (Fin 2) (Fin 2) F) (k : Fin 2) :
    (N.transform (chartMat c) (chartMat c') (chartMat_isUnit c) (chartMat_isUnit c')).LQ M k =
      (sqMat (chartMat c')).mulVec
        (N.LQ (!![0, 1; 1, c] * M * (!![0, 1; 1, c'] : Matrix (Fin 2) (Fin 2) F)ᵀ)) k := by
  simp [transform, blockLin, chartMat_inv]

theorem exists_chart [CharP F 2] [IsAlgClosed F] :
    ∃ (A B : Matrix (Fin 2) (Fin 2) F) (hA : IsUnit A) (hB : IsUnit B),
      (N.transform A B hA hB).IsChart := by
  classical
  -- choice of `c`
  obtain ⟨P, hP, hPφ⟩ : ∃ P : F[X], P ≠ 0 ∧ ∀ z, P.eval z ≠ 0 →
      (N.phi 0).eval z ≠ 0 ∨ (N.phi 1).eval z ≠ 0 := by
    rcases N.phi_ne_zero_somewhere with h | h
    · exact ⟨_, h, fun z hz => Or.inl hz⟩
    · exact ⟨_, h, fun z hz => Or.inr hz⟩
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (P.roots.toFinset ∪
    (Finset.univ.image fun t => N.u t 1 0 / N.u t 0 0) ∪
    (Finset.univ.image fun t => N.u t 1 1 / N.u t 0 1))
  simp only [Finset.mem_union, Multiset.mem_toFinset, Finset.mem_image, Finset.mem_univ,
    true_and, not_or, mem_roots hP, IsRoot] at hc
  obtain ⟨⟨hcP, hc1⟩, hc2⟩ := hc
  have hr : ∀ t, c * N.u t 0 0 + N.u t 1 0 ≠ 0 ∨ c * N.u t 0 1 + N.u t 1 1 ≠ 0 := by
    intro t
    by_contra h
    push Not at h
    obtain ⟨h1, h2⟩ := h
    by_cases h00 : N.u t 0 0 = 0
    · rw [h00, mul_zero, zero_add] at h1
      by_cases h01 : N.u t 0 1 = 0
      · rw [h01, mul_zero, zero_add] at h2
        apply N.u_ne t
        ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h1, h2]
      · exact hc2 ⟨t, by field_simp; linear_combination (norm := char2_ring) h2⟩
    · exact hc1 ⟨t, by field_simp; linear_combination (norm := char2_ring) h1⟩
  -- choice of `c'`
  obtain ⟨Q, hQ, hQψ⟩ : ∃ Q : F[X], Q ≠ 0 ∧ ∀ z, Q.eval z ≠ 0 →
      (N.psi 0).eval z ≠ 0 ∨ (N.psi 1).eval z ≠ 0 := by
    rcases N.psi_ne_zero_somewhere with h | h
    · exact ⟨_, h, fun z hz => Or.inl hz⟩
    · exact ⟨_, h, fun z hz => Or.inr hz⟩
  obtain ⟨c', hc'⟩ := Infinite.exists_notMem_finset (Q.roots.toFinset ∪
    (Finset.univ.image fun t => (c * N.u t 0 1 + N.u t 1 1) / (c * N.u t 0 0 + N.u t 1 0)))
  simp only [Finset.mem_union, Multiset.mem_toFinset, Finset.mem_image, Finset.mem_univ,
    true_and, not_or, mem_roots hQ, IsRoot] at hc'
  obtain ⟨hcQ, hc3⟩ := hc'
  refine ⟨chartMat c, chartMat c', chartMat_isUnit c, chartMat_isUnit c', ?_, ?_, ?_⟩
  · intro t
    have hval : (chartMat c * N.u t * (chartMat c')ᵀ) 0 0 =
        c' * (c * N.u t 0 0 + N.u t 1 0) + (c * N.u t 0 1 + N.u t 1 1) := by
      simp [chartMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]; ring
    change (chartMat c * N.u t * (chartMat c')ᵀ) 0 0 ≠ 0
    rw [hval]
    intro h
    by_cases h0 : c * N.u t 0 0 + N.u t 1 0 = 0
    · rw [h0, mul_zero, zero_add] at h
      rcases hr t with h' | h'
      · exact h' h0
      · exact h' h
    · exact hc3 ⟨t, by field_simp; linear_combination (norm := char2_ring) h⟩
  · rw [transform_LP_apply, transform_LP_apply]
    have e1 : (!![0, 1; 1, c] * e2 1 0 * (!![0, 1; 1, c'] : Matrix (Fin 2) (Fin 2) F)ᵀ) =
        e2 0 1 + c • e2 1 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [e2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail] <;> ring
    have e2' : (!![0, 1; 1, c] * e2 1 1 * (!![0, 1; 1, c'] : Matrix (Fin 2) (Fin 2) F)ᵀ) =
        (e2 0 0 + c • e2 1 0) + c' • (e2 0 1 + c • e2 1 1) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [e2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail] <;> ring
    rw [e1, e2', map_add, map_smul]
    have h0 := N.phi_eval 0 c
    have h1 := N.phi_eval 1 c
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0 h1
    simp only [sqMat, chartMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp
    by_contra h
    push Not at h
    obtain ⟨ha, hb⟩ := h
    rcases hPφ c hcP with h' | h'
    · apply h'
      rw [h0]
      have : (N.phi 1).eval c = 0 := by rw [h1]; linear_combination ha
      rw [h1] at this
      linear_combination (norm := char2_ring) hb + c' * this
    · apply h'; rw [h1]; linear_combination ha
  · rw [transform_LQ_apply, transform_LQ_apply]
    have e1 : (!![0, 1; 1, c] * e2 0 1 * (!![0, 1; 1, c'] : Matrix (Fin 2) (Fin 2) F)ᵀ) =
        e2 1 0 + c' • e2 1 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [e2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail] <;> ring
    have e2' : (!![0, 1; 1, c] * e2 1 1 * (!![0, 1; 1, c'] : Matrix (Fin 2) (Fin 2) F)ᵀ) =
        (e2 0 0 + c' • e2 0 1) + c • (e2 1 0 + c' • e2 1 1) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [e2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail] <;> ring
    rw [e1, e2', map_add, map_smul]
    have h0 := N.psi_eval 0 c'
    have h1 := N.psi_eval 1 c'
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0 h1
    simp only [sqMat, chartMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp
    by_contra h
    push Not at h
    obtain ⟨ha, hb⟩ := h
    rcases hQψ c' hcQ with h' | h'
    · apply h'
      rw [h0]
      have : (N.psi 1).eval c' = 0 := by rw [h1]; linear_combination ha
      rw [h1] at this
      linear_combination (norm := char2_ring) hb + c * this
    · apply h'; rw [h1]; linear_combination ha

end SmoothNodes

end OctonionRank
