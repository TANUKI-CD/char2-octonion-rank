import OctonionRank.LowerBound.SmoothJordanTheta

/-! The two contractions of the orientation equation for the Jordan twist. At a node
`u = p qᵀ` the forms `p^⊥ᵀ (D u) (Hᵀ p)^⊥` and `q^⊥ᵀ (D u) q^⊥` vanish; they have bidegrees
`(3,1)` and `(1,3)` and are therefore multiples of the split equations of the side
(`smooth_polar_pair_exclusion`, "contract `D(p ⊗ q')`"). We write them through square
coefficient maps `jordanL`, `jordanM` and apply the uniqueness of the split equations. -/

namespace OctonionRank

open Module Matrix

variable {F : Type*} [Field F]

namespace SmoothPairCore

variable (K : SmoothPairCore F)

/-- The functional `M ↦ (D M)₀₀ + (D M)₀₁ + (D M)₁₀`. -/
def jordanX (M : Matrix (Fin 2) (Fin 2) F) : F := K.D M 0 0 + K.D M 0 1 + K.D M 1 0

/-- The functional `M ↦ (D M)₀₁ + (D M)₁₀`. -/
def jordanY (M : Matrix (Fin 2) (Fin 2) F) : F := K.D M 0 1 + K.D M 1 0

/-- Square coefficients of the `(3,1)` contraction. -/
def jordanL : Matrix (Fin 2) (Fin 2) F →ₗ[F] (Fin 2 → F) where
  toFun u := ![K.D u 0 0 + K.jordanX (e2 1 0) * u 0 0 + K.jordanX (e2 1 1) * u 0 1,
    K.D u 1 0 + K.D u 1 1 + K.jordanX (e2 0 0) * u 1 0 + K.jordanX (e2 0 1) * u 1 1]
  map_add' u v := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c u := by ext i; fin_cases i <;> simp <;> ring

/-- Square coefficients of the `(1,3)` contraction. -/
def jordanM : Matrix (Fin 2) (Fin 2) F →ₗ[F] (Fin 2 → F) where
  toFun u := ![K.D u 0 0 + K.jordanY (e2 0 1) * u 0 0 + K.jordanY (e2 1 1) * u 1 0,
    K.D u 1 1 + K.jordanY (e2 0 0) * u 0 1 + K.jordanY (e2 1 0) * u 1 1]
  map_add' u v := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c u := by ext i; fin_cases i <;> simp <;> ring

theorem D_entry (u : Matrix (Fin 2) (Fin 2) F) (i j : Fin 2) :
    K.D u i j = u 0 0 * K.D (e2 0 0) i j + u 0 1 * K.D (e2 0 1) i j +
      u 1 0 * K.D (e2 1 0) i j + u 1 1 * K.D (e2 1 1) i j := by
  rw [lin_mat2 K.D u]; simp

theorem jordanL_split [CharP F 2] (hG : K.G = 1) (σ : F) (hH : K.H = !![σ, σ; 0, σ])
    (t : Fin 10) (v : Fin 2 → F) (hv : Matrix.vecMul v (K.N.u t) = 0) :
    v 0 ^ 2 * K.jordanL (K.N.u t) 0 + v 1 ^ 2 * K.jordanL (K.N.u t) 1 = 0 := by
  have h0 : v 0 * K.N.u t 0 0 + v 1 * K.N.u t 1 0 = 0 := by
    have := congrFun hv 0; simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_two] using this
  have h1 : v 0 * K.N.u t 0 1 + v 1 * K.N.u t 1 1 = 0 := by
    have := congrFun hv 1; simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_two] using this
  have E00 := K.D_entry (K.N.u t) 0 0
  have E01 := K.D_entry (K.N.u t) 0 1
  have E10 := K.D_entry (K.N.u t) 1 0
  obtain ⟨n00, n01, n10, n11⟩ := K.jordan_node_apply hG σ hH t
  simp only [jordanL, jordanX, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  set z := K.r' t + σ * K.r t
  linear_combination (norm := char2_ring)
    ((K.D (e2 1 0) 0 0 + K.D (e2 1 0) 0 1 + K.D (e2 1 0) 1 0) * v 0 +
      (K.D (e2 0 0) 0 0 + K.D (e2 0 0) 0 1 + K.D (e2 0 0) 1 0) * v 1) * h0 +
    ((K.D (e2 1 1) 0 0 + K.D (e2 1 1) 0 1 + K.D (e2 1 1) 1 0) * v 0 +
      (K.D (e2 0 1) 0 0 + K.D (e2 0 1) 0 1 + K.D (e2 0 1) 1 0) * v 1) * h1 +
    v 0 * v 1 * (E00 + E01 + E10) + (v 0 ^ 2 + v 0 * v 1) * n00 + v 0 * v 1 * n01 +
    (v 0 * v 1 + v 1 ^ 2) * n10 + v 1 ^ 2 * n11 +
    (z * (v 0 + v 1) + K.r t * σ * v 1) * h0 + z * v 1 * h1

theorem jordanM_split [CharP F 2] (hG : K.G = 1) (σ : F) (hH : K.H = !![σ, σ; 0, σ])
    (t : Fin 10) (w : Fin 2 → F) (hw : (K.N.u t).mulVec w = 0) :
    w 0 ^ 2 * K.jordanM (K.N.u t) 0 + w 1 ^ 2 * K.jordanM (K.N.u t) 1 = 0 := by
  have h0 : K.N.u t 0 0 * w 0 + K.N.u t 0 1 * w 1 = 0 := by
    have := congrFun hw 0; simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  have h1 : K.N.u t 1 0 * w 0 + K.N.u t 1 1 * w 1 = 0 := by
    have := congrFun hw 1; simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  have E01 := K.D_entry (K.N.u t) 0 1
  have E10 := K.D_entry (K.N.u t) 1 0
  obtain ⟨n00, n01, n10, n11⟩ := K.jordan_node_apply hG σ hH t
  simp only [jordanM, jordanY, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  set z := K.r' t + σ * K.r t
  linear_combination (norm := char2_ring)
    ((K.D (e2 0 1) 0 1 + K.D (e2 0 1) 1 0) * w 0 +
      (K.D (e2 0 0) 0 1 + K.D (e2 0 0) 1 0) * w 1) * h0 +
    ((K.D (e2 1 1) 0 1 + K.D (e2 1 1) 1 0) * w 0 +
      (K.D (e2 1 0) 0 1 + K.D (e2 1 0) 1 0) * w 1) * h1 +
    w 0 * w 1 * (E01 + E10) + w 0 ^ 2 * n00 + w 0 * w 1 * (n01 + n10) + w 1 ^ 2 * n11 +
    (z * w 0 + K.r t * σ * w 1) * h0 + z * w 1 * h1

/-- The `(3,1)` contraction is a multiple of the split equation `F`. -/
theorem jordanL_eq [CharP F 2] [IsAlgClosed F] (hG : K.G = 1) (σ : F)
    (hH : K.H = !![σ, σ; 0, σ]) : ∃ κ : F, K.jordanL = κ • K.N.LP :=
  K.N.unique31_nodes _ (K.jordanL_split hG σ hH)

/-- The `(1,3)` contraction is a multiple of the split equation `G`. -/
theorem jordanM_eq [CharP F 2] [IsAlgClosed F] (hG : K.G = 1) (σ : F)
    (hH : K.H = !![σ, σ; 0, σ]) : ∃ κ : F, K.jordanM = κ • K.N.LQ :=
  K.N.unique13_nodes _ (K.jordanM_split hG σ hH)

end SmoothPairCore

end OctonionRank
