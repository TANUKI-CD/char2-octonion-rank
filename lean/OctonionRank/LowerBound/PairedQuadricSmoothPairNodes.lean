import OctonionRank.LowerBound.PairedQuadricSmoothCone
import OctonionRank.LowerBound.DetPreserver

/-! Two Hodge-paired sides in smooth normal form can be brought to the same ten mixed blocks
by a block congruence of the second side. The map between the mixed blocks is a similitude
of the determinant (by the uniqueness of the quadric through the nodes), hence of the form
`X ↦ A X B` or `X ↦ A Xᵀ B`. -/

namespace OctonionRank

open Module Matrix RegularSide

variable {F : Type*} [Field F]

/-- Block diagonal `4 × 4` matrix. -/
def blockDiag2 (A B : Matrix (Fin 2) (Fin 2) F) : Matrix (Fin 4) (Fin 4) F :=
  !![A 0 0, A 0 1, 0, 0; A 1 0, A 1 1, 0, 0; 0, 0, B 0 0, B 0 1; 0, 0, B 1 0, B 1 1]

/-- Block antidiagonal `4 × 4` matrix. -/
def blockAnti2 (A B : Matrix (Fin 2) (Fin 2) F) : Matrix (Fin 4) (Fin 4) F :=
  !![0, 0, A 0 0, A 0 1; 0, 0, A 1 0, A 1 1; B 0 0, B 0 1, 0, 0; B 1 0, B 1 1, 0, 0]

theorem blockDiag2_det (A B : Matrix (Fin 2) (Fin 2) F) :
    (blockDiag2 A B).det = A.det * B.det := by
  rw [det_four_explicit]; simp [blockDiag2, Matrix.det_fin_two]; ring

theorem blockAnti2_det (A B : Matrix (Fin 2) (Fin 2) F) :
    (blockAnti2 A B).det = A.det * B.det := by
  rw [det_four_explicit]; simp [blockAnti2, Matrix.det_fin_two]; ring

theorem blockDiag2_isUnit {A B : Matrix (Fin 2) (Fin 2) F} (hA : IsUnit A) (hB : IsUnit B) :
    IsUnit (blockDiag2 A B) := by
  rw [Matrix.isUnit_iff_isUnit_det, blockDiag2_det]
  exact ((Matrix.isUnit_iff_isUnit_det A).mp hA).mul ((Matrix.isUnit_iff_isUnit_det B).mp hB)

theorem blockAnti2_isUnit {A B : Matrix (Fin 2) (Fin 2) F} (hA : IsUnit A) (hB : IsUnit B) :
    IsUnit (blockAnti2 A B) := by
  rw [Matrix.isUnit_iff_isUnit_det, blockAnti2_det]
  exact ((Matrix.isUnit_iff_isUnit_det A).mp hA).mul ((Matrix.isUnit_iff_isUnit_det B).mp hB)

theorem blockU_diag_congr (A B u : Matrix (Fin 2) (Fin 2) F) :
    blockU (blockDiag2 A B * embedSmooth u * (blockDiag2 A B)ᵀ) = A * u * Bᵀ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [blockU, blockDiag2, embedSmooth, Matrix.mul_apply, Fin.sum_univ_four,
      Fin.sum_univ_two] <;> ring

theorem blockU_anti_congr (A B u : Matrix (Fin 2) (Fin 2) F) :
    blockU (blockAnti2 A B * embedSmooth u * (blockAnti2 A B)ᵀ) = A * uᵀ * Bᵀ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [blockU, blockAnti2, embedSmooth, Matrix.mul_apply, Fin.sum_univ_four,
      Fin.sum_univ_two] <;> ring

theorem smooth_diag_congr [CharP F 2] (A B u : Matrix (Fin 2) (Fin 2) F) :
    SmoothPolar (blockDiag2 A B * embedSmooth u * (blockDiag2 A B)ᵀ) := by
  constructor <;>
    simp [blockDiag2, embedSmooth, Matrix.mul_apply, Fin.sum_univ_four]

theorem smooth_anti_congr [CharP F 2] (A B u : Matrix (Fin 2) (Fin 2) F) :
    SmoothPolar (blockAnti2 A B * embedSmooth u * (blockAnti2 A B)ᵀ) := by
  constructor <;>
    simp [blockAnti2, embedSmooth, Matrix.mul_apply, Fin.sum_univ_four]

/-- The mixed block as a linear map. -/
def blockULin : Matrix (Fin 4) (Fin 4) F →ₗ[F] Matrix (Fin 2) (Fin 2) F where
  toFun := blockU
  map_add' M N := by ext i j; fin_cases i <;> fin_cases j <;> simp [blockU]
  map_smul' c M := by ext i j; fin_cases i <;> fin_cases j <;> simp [blockU]

namespace RegularSide

/-- A congruent copy of a smooth side whose polar parts stay of smooth type is smooth. -/
theorem SmoothSide.congr [CharP F 2] {s : RegularSide F} (h : s.SmoothSide)
    (Z : Matrix (Fin 4) (Fin 4) F) (hZ : IsUnit Z)
    (hs : ∀ u : Matrix (Fin 2) (Fin 2) F, SmoothPolar (Z * embedSmooth u * Zᵀ)) :
    (s.congr Z hZ).SmoothSide where
  ind := s.congr_linearIndependent_of Z hZ h.ind
  hx := s.congr_x_ne_zero Z hZ h.hx
  hy := s.congr_y_ne_zero Z hZ h.hy
  four := by rw [s.congr_polarSpan_finrank]; exact h.four
  smooth t := by
    rw [s.congr_polarPart Z hZ t, ← embedSmooth_blockU (polar_isAlt s t) (h.smooth t)]
    exact hs _

/-- Two Hodge-paired smooth sides can be given the same mixed blocks. -/
theorem exists_common_nodes [CharP F 2] [IsAlgClosed F] {s₁ s₂ : RegularSide F}
    (hp : HodgePaired s₁ s₂) (h₁ : s₁.SmoothSide) (h₂ : s₂.SmoothSide) :
    ∃ (Z : Matrix (Fin 4) (Fin 4) F) (hZ : IsUnit Z), HodgePaired s₁ (s₂.congr Z hZ) ∧
      (s₂.congr Z hZ).SmoothSide ∧
      ∀ t, blockU (polarPart ((s₂.congr Z hZ).dyad t)) = blockU (polarPart (s₁.dyad t)) := by
  set N := h₁.nodes
  set N₂ := h₂.nodes
  obtain ⟨Pp, hPp⟩ := s₁.factor_cross s₂ hp.1 h₁.ind h₁.four polarPart
    (fun M hM => polarPart_alt hM)
  let W : Matrix (Fin 2) (Fin 2) F →ₗ[F] Matrix (Fin 2) (Fin 2) F := blockULin ∘ₗ Pp ∘ₗ embedSmooth
  have hu : ∀ t, embedSmooth (N.u t) = polarPart (s₁.dyad t) := fun t =>
    embedSmooth_blockU (polar_isAlt s₁ t) (h₁.smooth t)
  have hW : ∀ t, W (N.u t) = N₂.u t := by
    intro t
    simp only [W, LinearMap.comp_apply, hu, ← hPp]
    rfl
  let Bq : Matrix (Fin 2) (Fin 2) F →ₗ[F] Matrix (Fin 2) (Fin 2) F →ₗ[F] F :=
    LinearMap.mk₂ F (fun u v => W u 0 0 * W v 1 1 - W u 0 1 * W v 1 0)
      (fun _ _ _ => by simp [add_mul]; ring) (fun _ _ _ => by simp; ring)
      (fun _ _ _ => by simp [mul_add]; ring) (fun _ _ _ => by simp; ring)
  obtain ⟨ρ, hρ⟩ := N.unique22_nodes Bq (fun t => by
    simp only [Bq, LinearMap.mk₂_apply, hW]
    have := N₂.det_zero t
    rw [Matrix.det_fin_two] at this
    exact this)
  have hdetW : ∀ X, (W X).det = ρ * X.det := by
    intro X
    have := hρ X
    simp only [Bq, LinearMap.mk₂_apply] at this
    rw [Matrix.det_fin_two, this]
  -- `W` is injective, hence onto
  have hWinj : Function.Injective W := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu0
    have hmem : u ∈ Submodule.span F (Set.range N.u) := by rw [N.span_nodes]; trivial
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hmem
    have hpol2 : polarPart (s₂.combSig c) = embedSmooth (∑ t, c t • N₂.u t) := by
      simp only [combSig, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul]
      apply Finset.sum_congr rfl
      intro t _
      congr 1
      exact (embedSmooth_blockU (polar_isAlt s₂ t) (h₂.smooth t)).symm
    have hW0 : ∑ t, c t • N₂.u t = 0 := by
      rw [← hu0]; simp only [map_sum, map_smul, hW]
    have hp0 : polarPart (s₂.combSig c) = 0 := by rw [hpol2, hW0, map_zero]
    have halt₂ := s₂.alt_of_polar_zero_four h₂.ind h₂.four (s₂.combSig_mem_dyadSpan c) hp0
    obtain ⟨v, hv⟩ := s₂.exists_coef_of_alt h₂.ind c halt₂
    have h1 : s₁.combSig c = s₁.A v := by
      rw [s₁.A_eq_sum]
      simp only [combSig, LinearMap.coe_mk, AddHom.coe_mk, ← hp.1, hv]
    have hp1 : polarPart (s₁.combSig c) = 0 := by rw [h1]; exact polarPart_alt (s₁.alt v)
    have := congrArg blockU hp1
    simp only [combSig, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul] at this
    rw [show (0 : Matrix (Fin 2) (Fin 2) F) = blockU 0 by
      ext i j; fin_cases i <;> fin_cases j <;> rfl, ← this]
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    have hNu : ∀ t, N.u t = blockU (polarPart (s₁.dyad t)) := fun t => rfl
    fin_cases i <;> fin_cases j <;> simp [hNu, blockU, Matrix.sum_apply]
  have hdim : finrank F (Matrix (Fin 2) (Fin 2) F) = finrank F (Matrix (Fin 2) (Fin 2) F) := rfl
  have hWsurj : Function.Surjective W :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hWinj
  have hρ0 : ρ ≠ 0 := by
    obtain ⟨u₁, hu₁⟩ := hWsurj 1
    have := hdetW u₁
    rw [hu₁, Matrix.det_one] at this
    intro h0; rw [h0, zero_mul] at this; exact one_ne_zero this
  obtain ⟨A, B, hA, hB, hAB⟩ := det_similitude_preserver W ρ hρ0 hdetW
  have hdA := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hdB := (Matrix.isUnit_iff_isUnit_det B).mp hB
  have hu₂ : ∀ t, polarPart (s₂.dyad t) = embedSmooth (W (N.u t)) := by
    intro t; rw [hW]; exact (embedSmooth_blockU (polar_isAlt s₂ t) (h₂.smooth t)).symm
  rcases hAB with hAB | hAB
  · have hZ : IsUnit (blockDiag2 A⁻¹ (B⁻¹)ᵀ) :=
      blockDiag2_isUnit (Matrix.isUnit_nonsing_inv_iff.mpr hA)
        (by rw [Matrix.isUnit_transpose]; exact Matrix.isUnit_nonsing_inv_iff.mpr hB)
    refine ⟨_, hZ, hp.congr_right _ hZ, h₂.congr _ hZ (fun u => smooth_diag_congr _ _ u),
      fun t => ?_⟩
    rw [s₂.congr_polarPart _ hZ t, hu₂ t, hAB]
    change blockU (blockDiag2 A⁻¹ (B⁻¹)ᵀ * embedSmooth (A * N.u t * B) *
      (blockDiag2 A⁻¹ (B⁻¹)ᵀ)ᵀ) = N.u t
    rw [blockU_diag_congr, Matrix.transpose_transpose]
    simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdA, Matrix.one_mul]
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdB, Matrix.mul_one]
  · have hZ : IsUnit (blockAnti2 (Bᵀ)⁻¹ A⁻¹) :=
      blockAnti2_isUnit (Matrix.isUnit_nonsing_inv_iff.mpr (by rwa [Matrix.isUnit_transpose]))
        (Matrix.isUnit_nonsing_inv_iff.mpr hA)
    refine ⟨_, hZ, hp.congr_right _ hZ, h₂.congr _ hZ (fun u => smooth_anti_congr _ _ u),
      fun t => ?_⟩
    rw [s₂.congr_polarPart _ hZ t, hu₂ t, hAB]
    change blockU (blockAnti2 (Bᵀ)⁻¹ A⁻¹ * embedSmooth (A * (N.u t)ᵀ * B) *
      (blockAnti2 (Bᵀ)⁻¹ A⁻¹)ᵀ) = N.u t
    have hdBt : IsUnit Bᵀ.det := by rw [Matrix.det_transpose]; exact hdB
    have hdAt : IsUnit Aᵀ.det := by rw [Matrix.det_transpose]; exact hdA
    rw [blockU_anti_congr, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.nonsing_inv_mul _ hdBt, Matrix.one_mul, Matrix.mul_assoc,
      Matrix.transpose_nonsing_inv, Matrix.mul_nonsing_inv _ hdAt, Matrix.mul_one]

end RegularSide

end OctonionRank
