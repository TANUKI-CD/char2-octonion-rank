import OctonionRank.LowerBound.PairedQuadricSmoothCoreBasic

/-! The Jordan twist `H = σ [[1,1],[0,1]]` of a smooth pair core (`smooth_polar_pair_exclusion`,
section "Nonunit multiplier and moving decomposable kernels"): the operator `W = T + σ`, the
parameter `z = r' + σ r`, and the coefficient constraints on `D` coming from the identity `Θ = 0`
for the left kernel vector `u ↦ u₀₀` of `W`. -/

namespace OctonionRank

open Module Matrix

variable {F : Type*} [Field F]

/-- The operator `W u = uᵀ H + σ u` for the Jordan twist. -/
theorem jordan_W [CharP F 2] (σ : F) (u : Matrix (Fin 2) (Fin 2) F) :
    uᵀ * !![σ, σ; 0, σ] + σ • u =
      !![0, σ * (u 0 0 + u 0 1 + u 1 0); σ * (u 0 1 + u 1 0), σ * u 0 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> char2_ring

namespace SmoothPairCore

variable (K : SmoothPairCore F)

/-- The orientation equation for the Jordan twist, entrywise. -/
theorem jordan_node [CharP F 2] (hG : K.G = 1) (σ : F) (hH : K.H = !![σ, σ; 0, σ]) (t : Fin 10) :
    K.D (K.N.u t) = (K.r' t + σ * K.r t) • K.N.u t + K.r t •
      !![0, σ * (K.N.u t 0 0 + K.N.u t 0 1 + K.N.u t 1 0);
        σ * (K.N.u t 0 1 + K.N.u t 1 0), σ * K.N.u t 0 1] := by
  rw [K.eigen_W hG σ t, hH, jordan_W]

theorem jordan_node_apply [CharP F 2] (hG : K.G = 1) (σ : F) (hH : K.H = !![σ, σ; 0, σ])
    (t : Fin 10) :
    K.D (K.N.u t) 0 0 = (K.r' t + σ * K.r t) * K.N.u t 0 0 ∧
    K.D (K.N.u t) 0 1 = (K.r' t + σ * K.r t) * K.N.u t 0 1 +
      K.r t * (σ * (K.N.u t 0 0 + K.N.u t 0 1 + K.N.u t 1 0)) ∧
    K.D (K.N.u t) 1 0 = (K.r' t + σ * K.r t) * K.N.u t 1 0 +
      K.r t * (σ * (K.N.u t 0 1 + K.N.u t 1 0)) ∧
    K.D (K.N.u t) 1 1 = (K.r' t + σ * K.r t) * K.N.u t 1 1 + K.r t * (σ * K.N.u t 0 1) := by
  have h := K.jordan_node hG σ hH t
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [h] <;> simp

/-- The parameter `z = r' + σ r` satisfies `z² + z = (σ² + σ) r`. -/
theorem jordan_z_sq [CharP F 2] (hG : K.G = 1) (σ : F) (hH : K.H = !![σ, σ; 0, σ]) (t : Fin 10) :
    (K.r' t + σ * K.r t) ^ 2 + (K.r' t + σ * K.r t) = (σ ^ 2 + σ) * K.r t := by
  have rk := K.rk2 t
  rw [hG, hH, Matrix.det_one, Matrix.det_fin_two_of] at rk
  linear_combination (norm := char2_ring) rk

/-- The identity `Θ = 0` on rank-one matrices for the Jordan twist. -/
theorem jordan_theta [CharP F 2] [IsAlgClosed F] (hG : K.G = 1) (σ : F) (hσ : σ ≠ 0)
    (hH : K.H = !![σ, σ; 0, σ]) (u : Matrix (Fin 2) (Fin 2) F) (hu : u.det = 0) :
    (σ + 1) * ((K.D u 0 1 + K.D u 1 0) * u 0 0 + K.D u 0 0 * (u 0 1 + u 1 0)) +
      K.D u 0 0 ^ 2 + K.D u 0 0 * u 0 0 = 0 := by
  have hdet : σ ^ 2 = K.H.det := by rw [hH, Matrix.det_fin_two_of]; ring
  have h := K.theta hG σ hdet (σ • entry2 0 0) (entry2 0 1 + entry2 1 0)
    (fun u => by rw [hH, jordan_W]; simp)
    (fun u => by rw [hH, jordan_W]; simp; char2_ring) u hu
  simp only [LinearMap.smul_apply, LinearMap.add_apply, entry2_apply, smul_eq_mul] at h
  have h2 : σ ^ 2 * ((σ + 1) * ((K.D u 0 1 + K.D u 1 0) * u 0 0 + K.D u 0 0 * (u 0 1 + u 1 0)) +
      K.D u 0 0 ^ 2 + K.D u 0 0 * u 0 0) = 0 := by linear_combination h
  exact (mul_eq_zero.mp h2).resolve_left (pow_ne_zero 2 hσ)

/-- The coefficient constraints on `D` from `Θ = 0`. Here `d i j = (D e_ij)₀₀` and
`m i j = (D e_ij)₀₁ + (D e_ij)₁₀`. -/
theorem jordan_coeffs [CharP F 2] [IsAlgClosed F] (hG : K.G = 1) (σ : F) (hσ : σ ≠ 0)
    (hH : K.H = !![σ, σ; 0, σ]) :
    let d : Fin 2 → Fin 2 → F := fun i j => K.D (e2 i j) 0 0
    let m : Fin 2 → Fin 2 → F := fun i j => K.D (e2 i j) 0 1 + K.D (e2 i j) 1 0
    (σ + 1) * m 0 0 + d 0 0 ^ 2 + d 0 0 = 0 ∧
    (σ + 1) * d 0 1 + d 0 1 ^ 2 = 0 ∧
    (σ + 1) * d 1 0 + d 1 0 ^ 2 = 0 ∧
    d 1 1 = 0 ∧
    (σ + 1) * (m 0 1 + d 0 0) + d 0 1 = 0 ∧
    (σ + 1) * (m 1 0 + d 0 0) + d 1 0 = 0 ∧
    (σ + 1) * (m 1 1 + d 0 1 + d 1 0) = 0 := by
  intro d m
  have T := K.jordan_theta hG σ hσ hH
  have hd : ∀ i j : Fin 2, (e2 i j : Matrix (Fin 2) (Fin 2) F).det = 0 := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [e2, Matrix.det_fin_two]
  have c1 := T _ (hd 0 0)
  have c2 := T _ (hd 0 1)
  have c3 := T _ (hd 1 0)
  have c4 := T _ (hd 1 1)
  have c5 := T (e2 0 0 + e2 0 1) (by simp [e2, Matrix.det_fin_two])
  have c6 := T (e2 0 0 + e2 1 0) (by simp [e2, Matrix.det_fin_two])
  have c7 := T (e2 0 0 + e2 0 1 + e2 1 0 + e2 1 1) (by simp [e2, Matrix.det_fin_two])
  simp only [map_add, Matrix.add_apply, e2_apply] at c1 c2 c3 c4 c5 c6 c7
  simp at c1 c2 c3 c4 c5 c6 c7
  have h11 : d 1 1 = 0 := by
    have : d 1 1 ^ 2 = 0 := by simpa [d] using c4
    exact pow_eq_zero_iff (by norm_num) |>.mp this
  refine ⟨?_, ?_, ?_, h11, ?_, ?_, ?_⟩
  · simp only [d, m]; linear_combination c1
  · simp only [d]; linear_combination c2
  · simp only [d]; linear_combination c3
  · simp only [d, m]; linear_combination (norm := char2_ring) c5 - c1 - c2
  · simp only [d, m]; linear_combination (norm := char2_ring) c6 - c1 - c3
  · simp only [d, m] at h11 ⊢
    linear_combination (norm := char2_ring) c7 - c5 - c6 + c1 +
      (K.D (e2 1 1) 0 0 + 1) * h11
end SmoothPairCore

end OctonionRank
