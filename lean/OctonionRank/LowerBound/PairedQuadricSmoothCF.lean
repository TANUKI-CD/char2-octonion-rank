import OctonionRank.LowerBound.PairedQuadricCFSide

/-! A smooth side cannot be paired with a side of common-factor type
(`regular_pencil_paired_quadrics`, section "A smooth side cannot pair with a common factor").
The square-coefficient maps of the smooth side factor through the projected diagonal of the
common-factor side, by the curve dichotomy and the conic obstruction; then both pure blocks of
the smooth side are congruences of the projected blocks, which contradicts the Hodge pairing. -/

namespace OctonionRank

open Module Matrix RegularSide Polynomial

variable {F : Type*} [Field F]

/-- Transposition of `2 × 2` matrices as a linear map. -/
def transposeLin : Matrix (Fin 2) (Fin 2) F →ₗ[F] Matrix (Fin 2) (Fin 2) F where
  toFun M := Mᵀ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem transposeLin_apply (M : Matrix (Fin 2) (Fin 2) F) : transposeLin M = Mᵀ := rfl

namespace SmoothNodes

variable (N : SmoothNodes F)

/-- Exchange of the two planes. -/
def swap : SmoothNodes F where
  u t := (N.u t)ᵀ
  LP := N.LQ ∘ₗ transposeLin
  LQ := N.LP ∘ₗ transposeLin
  det_zero t := by rw [Matrix.det_transpose]; exact N.det_zero t
  indep S hS c hc := by
    apply N.indep S hS c
    have := congrArg Matrix.transpose hc
    simpa [Matrix.transpose_sum] using this
  splitP t v hv := by
    rw [Matrix.vecMul_transpose] at hv
    simpa [transposeLin_apply] using N.splitQ t v hv
  splitQ t w hw := by
    rw [Matrix.mulVec_transpose] at hw
    simpa [transposeLin_apply] using N.splitP t w hw
  LP_ne h := by
    apply N.LQ_ne; ext M i
    have := LinearMap.congr_fun h Mᵀ
    simpa [transposeLin_apply] using congrFun this i
  LQ_ne h := by
    apply N.LP_ne; ext M i
    have := LinearMap.congr_fun h Mᵀ
    simpa [transposeLin_apply] using congrFun this i

/-- The curve dichotomy without a chart: either the first square-coefficient map is a linear
function of `Λ` at the nodes, or the conic alternative holds. -/
theorem cf_dichotomy_nodes [CharP F 2] [IsAlgClosed F]
    (Λ M : Matrix (Fin 2) (Fin 2) F →ₗ[F] (Fin 3 → F))
    (hrel : ∀ t k l, Λ (N.u t) k * M (N.u t) l ^ 2 = Λ (N.u t) l * M (N.u t) k ^ 2)
    (hMind : ∀ ν : Fin 3 → F, (∀ t, ∑ k, ν k * M (N.u t) k = 0) → ν = 0)
    (hΛind : ∀ ν : Fin 3 → F, (∀ t, ∑ k, ν k * Λ (N.u t) k = 0) → ν = 0) :
    (∃ Θ : (Fin 3 → F) →ₗ[F] (Fin 2 → F), ∀ t, N.LP (N.u t) = Θ (Λ (N.u t))) ∨
    (∃ (Q : Fin 3 → Fin 3 → F) (g : Fin 10 → Fin 3 → F) (ρ : Fin 10 → F),
      (∃ y, quad3 Q y ≠ 0) ∧ (∀ t, quad3 Q (g t) = 0) ∧ ∀ t k, Λ (N.u t) k = ρ t * g t k ^ 2) := by
  obtain ⟨A, B, hA, hB, hc⟩ := N.exists_chart
  set N' := N.transform A B hA hB
  have hu : ∀ t, blockLin A⁻¹ B⁻¹ (N'.u t) = N.u t := fun t => block_cancel hA hB (N.u t)
  have hdis := N'.cf_dichotomy hc (Λ ∘ₗ blockLin A⁻¹ B⁻¹) (M ∘ₗ blockLin A⁻¹ B⁻¹)
    (fun t k l => by simp only [LinearMap.comp_apply, hu]; exact hrel t k l)
    (fun ν h => hMind ν (fun t => by have := h t; simpa only [LinearMap.comp_apply, hu] using this))
    (fun ν h => hΛind ν (fun t => by have := h t; simpa only [LinearMap.comp_apply, hu] using this))
  rcases hdis with ⟨Θ, hΘ⟩ | ⟨Q, g, ρ, h1, h2, h3⟩
  · left
    have hdA : IsUnit (sqMat A).det := by
      have : (sqMat A).det = A.det ^ 2 := by simp [sqMat, Matrix.det_fin_two]; char2_ring
      rw [this]; exact ((Matrix.isUnit_iff_isUnit_det A).mp hA).pow 2
    refine ⟨(sqMat A)⁻¹.mulVecLin ∘ₗ Θ, fun t => ?_⟩
    have := hΘ (N'.u t)
    simp only [N', transform, LinearMap.comp_apply, Matrix.mulVecLin_apply] at this
    simp only [blockLin, LinearMap.coe_mk, AddHom.coe_mk] at this hu
    rw [block_cancel hA hB] at this
    simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply]
    rw [← this, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdA, Matrix.one_mulVec]
  · right
    refine ⟨Q, g, ρ, h1, h2, fun t k => ?_⟩
    have := h3 t k
    simp only [LinearMap.comp_apply, hu] at this
    exact this

end SmoothNodes

end OctonionRank
