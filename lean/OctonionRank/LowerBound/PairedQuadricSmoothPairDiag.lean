import OctonionRank.LowerBound.PairedQuadricSmoothPairNodes

/-! Uniqueness of the split equations through the nodes of a smooth side, without a chart:
a square-coefficient map splitting at all ten nodes is a multiple of the given one. For two
smooth sides with the same mixed blocks, the diagonals and the pure off-diagonal entries of the
dyads are therefore proportional. -/

namespace OctonionRank

open Module Matrix RegularSide Polynomial

variable {F : Type*} [Field F]

namespace SmoothNodes

variable (N : SmoothNodes F)

/-- Replacement of the first square-coefficient map. -/
def withLP (L : Matrix (Fin 2) (Fin 2) F →ₗ[F] (Fin 2 → F))
    (hL : ∀ t (v : Fin 2 → F), Matrix.vecMul v (N.u t) = 0 →
      v 0 ^ 2 * L (N.u t) 0 + v 1 ^ 2 * L (N.u t) 1 = 0) (hL0 : L ≠ 0) : SmoothNodes F :=
  { N with LP := L, splitP := hL, LP_ne := hL0 }

/-- Uniqueness of the `(3,1)` split equation through the nodes. -/
theorem unique31_nodes [CharP F 2] [IsAlgClosed F] (L : Matrix (Fin 2) (Fin 2) F →ₗ[F] (Fin 2 → F))
    (hL : ∀ t (v : Fin 2 → F), Matrix.vecMul v (N.u t) = 0 →
      v 0 ^ 2 * L (N.u t) 0 + v 1 ^ 2 * L (N.u t) 1 = 0) : ∃ κ : F, L = κ • N.LP := by
  by_cases hL0 : L = 0
  · exact ⟨0, by rw [hL0, zero_smul]⟩
  obtain ⟨A, B, hA, hB, hc⟩ := N.exists_chart
  set N' := N.transform A B hA hB with hN'
  have hsplit := ((N.withLP L hL hL0).transform A B hA hB).splitP
  let L' : Matrix (Fin 2) (Fin 2) F →ₗ[F] (Fin 2 → F) :=
    (sqMat A).mulVecLin ∘ₗ L ∘ₗ blockLin A⁻¹ B⁻¹
  have h : ∀ t, N'.nx t ^ 2 * coordLin L' 0 (N'.u t) + coordLin L' 1 (N'.u t) = 0 := by
    intro t
    have hu := N'.u_eq hc t
    have hv : Matrix.vecMul ![N'.nx t, 1] (N'.u t) = 0 := by
      rw [hu]; funext j; fin_cases j <;> simp [Matrix.vecMul, dotProduct] <;> char2_ring
    have := hsplit t _ hv
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, one_pow,
      one_mul] at this
    exact this
  obtain ⟨κ, h0, h1⟩ := N'.unique31 hc _ _ h
  have hcoef : ∀ i j k, L' (e2 i j) k = κ * N'.LP (e2 i j) k := by
    intro i j k
    have hj : cubicOf (coordLin L' 0) (coordLin L' 1) j =
        C κ * cubicOf (coordLin N'.LP 0) (coordLin N'.LP 1) j := by
      fin_cases j
      · exact h0
      · exact h1
    have c0 := congrArg (fun p => coeff p 0) hj
    have c1 := congrArg (fun p => coeff p 1) hj
    have c2 := congrArg (fun p => coeff p 2) hj
    have c3 := congrArg (fun p => coeff p 3) hj
    simp only [coeff_C_mul] at c0 c1 c2 c3
    rw [(cubicOf_coeff _ _ j).1, (cubicOf_coeff _ _ j).1] at c0
    rw [(cubicOf_coeff _ _ j).2.1, (cubicOf_coeff _ _ j).2.1] at c1
    rw [(cubicOf_coeff _ _ j).2.2.1, (cubicOf_coeff _ _ j).2.2.1] at c2
    rw [(cubicOf_coeff _ _ j).2.2.2, (cubicOf_coeff _ _ j).2.2.2] at c3
    simp only [coordLin, LinearMap.comp_apply, LinearMap.proj_apply] at c0 c1 c2 c3
    fin_cases i <;> fin_cases k <;> assumption
  have hL' : L' = κ • N'.LP := by
    ext M k
    rw [lin_mat2 L' M, LinearMap.smul_apply, lin_mat2 N'.LP M]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hcoef]
    ring
  have hdA : IsUnit (sqMat A).det := by
    have : (sqMat A).det = A.det ^ 2 := by simp [sqMat, Matrix.det_fin_two]; char2_ring
    rw [this]; exact ((Matrix.isUnit_iff_isUnit_det A).mp hA).pow 2
  refine ⟨κ, ?_⟩
  ext M k
  have := LinearMap.congr_fun hL' (A * M * Bᵀ)
  simp only [L', N', transform, LinearMap.comp_apply, LinearMap.smul_apply,
    Matrix.mulVecLin_apply, blockLin, LinearMap.coe_mk, AddHom.coe_mk, block_cancel hA hB] at this
  have h2 := congrArg (fun r => (sqMat A)⁻¹.mulVec r) this
  simp only [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdA,
    Matrix.one_mulVec] at h2
  rw [h2]; rfl

/-- Uniqueness of the `(1,3)` split equation through the nodes. -/
theorem unique13_nodes [CharP F 2] [IsAlgClosed F] (L : Matrix (Fin 2) (Fin 2) F →ₗ[F] (Fin 2 → F))
    (hL : ∀ t (w : Fin 2 → F), (N.u t).mulVec w = 0 →
      w 0 ^ 2 * L (N.u t) 0 + w 1 ^ 2 * L (N.u t) 1 = 0) : ∃ κ : F, L = κ • N.LQ := by
  obtain ⟨κ, hκ⟩ := N.swap.unique31_nodes (L ∘ₗ transposeLin) (fun t v hv => by
    rw [show N.swap.u t = (N.u t)ᵀ from rfl, Matrix.vecMul_transpose] at hv
    simpa [transposeLin_apply, show N.swap.u t = (N.u t)ᵀ from rfl] using hL t v hv)
  refine ⟨κ, ?_⟩
  ext M k
  have := LinearMap.congr_fun hκ Mᵀ
  simpa [transposeLin_apply, swap] using congrFun this k

end SmoothNodes

namespace RegularSide

/-- Two smooth sides with the same mixed blocks have proportional diagonals. -/
theorem diag_proportional [CharP F 2] [IsAlgClosed F] {s₁ s : RegularSide F}
    (h₁ : s₁.SmoothSide) (h : s.SmoothSide)
    (hsame : ∀ t, blockU (polarPart (s.dyad t)) = blockU (polarPart (s₁.dyad t))) :
    ∃ μ ν : F, μ ≠ 0 ∧ ν ≠ 0 ∧ ∀ t, s.dyad t 0 0 = μ * s₁.dyad t 0 0 ∧
      s.dyad t 1 1 = μ * s₁.dyad t 1 1 ∧ s.dyad t 2 2 = ν * s₁.dyad t 2 2 ∧
      s.dyad t 3 3 = ν * s₁.dyad t 3 3 := by
  set N := h₁.nodes
  set N₂ := h.nodes
  have hu : ∀ t, N₂.u t = N.u t := hsame
  obtain ⟨μ, hμ⟩ := N.unique31_nodes N₂.LP (fun t v hv => by
    rw [← hu] at hv ⊢; exact N₂.splitP t v hv)
  obtain ⟨ν, hν⟩ := N.unique13_nodes N₂.LQ (fun t w hw => by
    rw [← hu] at hw ⊢; exact N₂.splitQ t w hw)
  have hμ0 : μ ≠ 0 := by
    intro h0; apply N₂.LP_ne; rw [hμ, h0, zero_smul]
  have hν0 : ν ≠ 0 := by
    intro h0; apply N₂.LQ_ne; rw [hν, h0, zero_smul]
  refine ⟨μ, ν, hμ0, hν0, fun t => ?_⟩
  have eP₂ := h.exists_LP.choose_spec t
  have eQ₂ := h.exists_LQ.choose_spec t
  have eP₁ := h₁.exists_LP.choose_spec t
  have eQ₁ := h₁.exists_LQ.choose_spec t
  have hP : N₂.LP (N₂.u t) = μ • N.LP (N.u t) := by rw [hu, hμ]; rfl
  have hQ : N₂.LQ (N₂.u t) = ν • N.LQ (N.u t) := by rw [hu, hν]; rfl
  change h.exists_LP.choose (blockU (polarPart (s.dyad t))) =
    μ • h₁.exists_LP.choose (blockU (polarPart (s₁.dyad t))) at hP
  change h.exists_LQ.choose (blockU (polarPart (s.dyad t))) =
    ν • h₁.exists_LQ.choose (blockU (polarPart (s₁.dyad t))) at hQ
  rw [eP₂, eP₁] at hP
  rw [eQ₂, eQ₁] at hQ
  have a := congrFun hP 0; have b := congrFun hP 1
  have c := congrFun hQ 0; have d := congrFun hQ 1
  simp at a b c d
  exact ⟨a, b, c, d⟩

/-- The pure off-diagonal entries of a dyad of smooth type are square roots of products of
diagonal entries. -/
theorem dyad_pure_sq [CharP F 2] (s : RegularSide F) (h : s.SmoothSide) (t : Fin 10) :
    s.dyad t 0 1 ^ 2 = s.dyad t 0 0 * s.dyad t 1 1 ∧
      s.dyad t 2 3 ^ 2 = s.dyad t 2 2 * s.dyad t 3 3 := by
  have h01 := (h.smooth t).1
  have h23 := (h.smooth t).2
  simp only [polarPart_apply, dyad] at h01 h23 ⊢
  constructor
  · linear_combination (norm := char2_ring) (s.x t 0 * s.y t 1) * h01
  · linear_combination (norm := char2_ring) (s.x t 2 * s.y t 3) * h23

/-- Proportionality of the pure off-diagonal entries. -/
theorem pure_proportional [CharP F 2] [IsAlgClosed F] {s₁ s : RegularSide F}
    (h₁ : s₁.SmoothSide) (h : s.SmoothSide)
    (hsame : ∀ t, blockU (polarPart (s.dyad t)) = blockU (polarPart (s₁.dyad t))) :
    ∃ μ ν : F, μ ≠ 0 ∧ ν ≠ 0 ∧ ∀ t, s.dyad t 0 0 = μ * s₁.dyad t 0 0 ∧
      s.dyad t 1 1 = μ * s₁.dyad t 1 1 ∧ s.dyad t 2 2 = ν * s₁.dyad t 2 2 ∧
      s.dyad t 3 3 = ν * s₁.dyad t 3 3 ∧ s.dyad t 0 1 = μ * s₁.dyad t 0 1 ∧
      s.dyad t 2 3 = ν * s₁.dyad t 2 3 := by
  obtain ⟨μ, ν, hμ, hν, hd⟩ := diag_proportional h₁ h hsame
  refine ⟨μ, ν, hμ, hν, fun t => ?_⟩
  obtain ⟨a, b, c, d⟩ := hd t
  obtain ⟨p₁, q₁⟩ := dyad_pure_sq s₁ h₁ t
  obtain ⟨p, q⟩ := dyad_pure_sq s h t
  refine ⟨a, b, c, d, ?_, ?_⟩
  · have : (s.dyad t 0 1 - μ * s₁.dyad t 0 1) ^ 2 = 0 := by
      linear_combination (norm := char2_ring) p - μ ^ 2 * p₁ + (s₁.dyad t 1 1 * μ) * a +
        (s.dyad t 0 0) * b
    exact sub_eq_zero.mp (pow_eq_zero_iff (by norm_num) |>.mp this)
  · have : (s.dyad t 2 3 - ν * s₁.dyad t 2 3) ^ 2 = 0 := by
      linear_combination (norm := char2_ring) q - ν ^ 2 * q₁ + (s₁.dyad t 3 3 * ν) * c +
        (s.dyad t 2 2) * d
    exact sub_eq_zero.mp (pow_eq_zero_iff (by norm_num) |>.mp this)

end RegularSide

end OctonionRank
