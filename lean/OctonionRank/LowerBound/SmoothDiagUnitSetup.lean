import OctonionRank.LowerBound.PairedQuadricSmoothCoreBasic
import OctonionRank.LowerBound.SmoothDiagUnitCount

/-! Coordinates for the Cramer-curve count of the unit diagonal twist
(`smooth_polar_pair_exclusion`, section "The unit multiplier"): the coordinate vector of a
`2 × 2` matrix, the coefficient vector of a linear form, linear independence of at most four
nodes, and the value of the rank-one Cramer polynomial at the parameter where the pencil is
the twist itself. -/

namespace OctonionRank

open Module Matrix Polynomial

variable {F : Type*} [Field F]

/-- Coordinates `(u₀₀, u₀₁, u₁₀, u₁₁)` of a `2 × 2` matrix. -/
def vec4 : Matrix (Fin 2) (Fin 2) F →ₗ[F] (Fin 4 → F) where
  toFun u := ![u 0 0, u 0 1, u 1 0, u 1 1]
  map_add' u v := by ext k; fin_cases k <;> rfl
  map_smul' c u := by ext k; fin_cases k <;> rfl

theorem vec4_injective : Function.Injective (vec4 : Matrix (Fin 2) (Fin 2) F →ₗ[F] _) := by
  intro u v h
  have h' := congrFun h
  ext i j; fin_cases i <;> fin_cases j
  · exact h' 0
  · exact h' 1
  · exact h' 2
  · exact h' 3

/-- Coefficient vector of a linear form on `2 × 2` matrices. -/
def coeffs4 (L : Matrix (Fin 2) (Fin 2) F →ₗ[F] F) : Fin 4 → F :=
  ![L (e2 0 0), L (e2 0 1), L (e2 1 0), L (e2 1 1)]

theorem coeffs4_dot (L : Matrix (Fin 2) (Fin 2) F →ₗ[F] F) (u : Matrix (Fin 2) (Fin 2) F) :
    coeffs4 L ⬝ᵥ vec4 u = L u := by
  rw [lin_mat2 L u]
  simp [coeffs4, vec4, dotProduct, Fin.sum_univ_four]
  ring

namespace SmoothNodes

variable (N : SmoothNodes F)

/-- At most four nodes are linearly independent. -/
theorem li_of_card (S : Finset (Fin 10)) (hS : S.card ≤ 4) :
    LinearIndependent F (fun τ : S => N.u τ) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  let c : Fin 10 → F := fun τ => if h : τ ∈ S then g ⟨τ, h⟩ else 0
  have hsum : ∑ τ ∈ S, c τ • N.u τ = 0 := by
    rw [← hg, ← Finset.sum_coe_sort S]
    apply Finset.sum_congr rfl; intro τ _; simp [c, τ.2]
  have := N.indep S hS c hsum i i.2
  simpa [c, i.2] using this

end SmoothNodes

/-- The three rows of the twist `W` on the coordinates `00, 01, 11`. -/
def twistRows (t t' : F) : Fin 3 → Fin 4 → F :=
  ![![t + 1, 0, 0, 0], ![0, 1, t', 0], ![0, 0, 0, t' + 1]]

/-- The rank-one Cramer polynomial of the twist rows. -/
theorem twist_cramer_value [CharP F 2] (t t' : F) :
    (rowMat (twistRows t t') (Pi.single 0 1)).det * (rowMat (twistRows t t') (Pi.single 3 1)).det -
      (rowMat (twistRows t t') (Pi.single 1 1)).det * (rowMat (twistRows t t') (Pi.single 2 1)).det =
      (t + 1) ^ 2 * (t' + 1) ^ 2 * t' := by
  simp [rowMat, twistRows, det_succ_row_zero, Fin.sum_univ_succ, Pi.single_apply, Fin.succAbove]
  char2_ring

end OctonionRank
