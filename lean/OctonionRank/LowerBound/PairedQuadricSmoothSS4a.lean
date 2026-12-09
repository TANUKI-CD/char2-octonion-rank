import OctonionRank.LowerBound.PairedQuadricSmoothSS3b

/-! Counting tools for the nodes of a smooth side: distinct nodes are not orthogonal for the
polar form of the determinant, and bounds for the number of nodes satisfying linear
equations of special shapes. -/

namespace OctonionRank

open Module Matrix Polynomial Finset

variable {F : Type*} [Field F]

/-- A nonzero singular `2 × 2` matrix is an outer product. -/
theorem rank_one_param (u : Matrix (Fin 2) (Fin 2) F) (hu : u.det = 0) :
    ∃ p q : Fin 2 → F, u = Matrix.vecMulVec p q := by
  rw [Matrix.det_fin_two] at hu
  by_cases h0 : u 0 0 ≠ 0
  · refine ⟨![1, u 1 0 / u 0 0], ![u 0 0, u 0 1], ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.vecMulVec_apply] <;> field_simp
    linear_combination hu
  · push Not at h0
    by_cases h1 : u 0 1 ≠ 0
    · have h10 : u 1 0 = 0 := by
        rw [h0, zero_mul, zero_sub, neg_eq_zero] at hu
        exact (mul_eq_zero.mp hu).resolve_left h1
      refine ⟨![1, u 1 1 / u 0 1], ![u 0 0, u 0 1], ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.vecMulVec_apply, h0, h10] <;>
        field_simp
    · push Not at h1
      refine ⟨![0, 1], ![u 1 0, u 1 1], ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.vecMulVec_apply, h0, h1]

namespace SmoothNodes

variable (N : SmoothNodes F)

/-- Distinct nodes are not orthogonal for the polar form of the determinant. -/
theorem polar_ne [CharP F 2] [IsAlgClosed F] {s s' : Fin 10} (hss : s ≠ s') :
    N.u s 0 0 * N.u s' 1 1 + N.u s 1 1 * N.u s' 0 0 + N.u s 0 1 * N.u s' 1 0 +
      N.u s 1 0 * N.u s' 0 1 ≠ 0 := by
  intro h0
  obtain ⟨p, q, hpq⟩ := rank_one_param _ (N.det_zero s)
  obtain ⟨p', q', hpq'⟩ := rank_one_param _ (N.det_zero s')
  have hp : p ≠ 0 := by intro h; apply N.u_ne s; rw [hpq, h]; simp
  have hq : q ≠ 0 := by intro h; apply N.u_ne s; rw [hpq, h]; simp
  rw [hpq, hpq'] at h0
  simp only [Matrix.vecMulVec_apply] at h0
  have hfac : (p 0 * p' 1 + p 1 * p' 0) * (q 0 * q' 1 + q 1 * q' 0) = 0 := by
    linear_combination h0
  rcases mul_eq_zero.mp hfac with h | h
  · apply hss
    refine N.left_ker_unique ![p 1, p 0] ?_ ?_ ?_
    · intro hv; apply hp; funext i; fin_cases i
      · simpa using congrFun hv 1
      · simpa using congrFun hv 0
    · rw [hpq]; funext j
      simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.vecMulVec_apply]
      char2_ring
    · rw [hpq']; funext j
      simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.vecMulVec_apply]
      linear_combination (norm := char2_ring) q' j * h
  · apply hss
    refine N.right_ker_unique ![q 1, q 0] ?_ ?_ ?_
    · intro hv; apply hq; funext i; fin_cases i
      · simpa using congrFun hv 1
      · simpa using congrFun hv 0
    · rw [hpq]; funext j
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.vecMulVec_apply]
      char2_ring
    · rw [hpq']; funext j
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.vecMulVec_apply]
      linear_combination (norm := char2_ring) p' j * h

/-- Nodes on a nonzero mixed hyperplane: at most three. -/
theorem card_le_three_mixed (S : Finset (Fin 10)) (a b : F) (hab : a ≠ 0 ∨ b ≠ 0)
    (h : ∀ s ∈ S, a * N.u s 0 1 + b * N.u s 1 0 = 0) : S.card ≤ 3 := by
  refine N.card_le_of_mem_subspace _ 3 (finrank_ker_planeLin (a := 0) (b := b) (c := a) (d := 0)
    (by rcases hab with h | h; exacts [Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inl h)]))
    (by norm_num) S fun s hs => ?_
  rw [LinearMap.mem_ker]
  simp only [planeLin, LinearMap.coe_mk, AddHom.coe_mk]
  linear_combination h s hs

/-- Nodes satisfying a nonzero mixed equation and an equation with nonzero pure part: at most
two. -/
theorem card_le_two_mixed_pure (S : Finset (Fin 10)) (a b c d e g : F) (hab : a ≠ 0 ∨ b ≠ 0)
    (hcd : c ≠ 0 ∨ d ≠ 0) (h1 : ∀ s ∈ S, a * N.u s 0 1 + b * N.u s 1 0 = 0)
    (h2 : ∀ s ∈ S, c * N.u s 0 0 + d * N.u s 1 1 + e * N.u s 0 1 + g * N.u s 1 0 = 0) :
    S.card ≤ 2 := by
  let Φ : Matrix (Fin 2) (Fin 2) F →ₗ[F] (Fin 2 → F) :=
    { toFun := fun u => ![c * u 0 0 + d * u 1 1 + e * u 0 1 + g * u 1 0, a * u 0 1 + b * u 1 0]
      map_add' := fun u v => by funext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r u => by funext i; fin_cases i <;> simp <;> ring }
  have hsurj : Function.Surjective Φ := by
    intro y
    obtain ⟨κ, hκ⟩ : ∃ κ, Φ κ 1 = 1 := by
      rcases hab with ha | hb
      · exact ⟨a⁻¹ • e2 0 1, by simp [Φ, e2, ha]⟩
      · exact ⟨b⁻¹ • e2 1 0, by simp [Φ, e2, hb]⟩
    obtain ⟨π, hπ0, hπ1⟩ : ∃ π, Φ π 0 = 1 ∧ Φ π 1 = 0 := by
      rcases hcd with hc | hd
      · exact ⟨c⁻¹ • e2 0 0, by simp [Φ, e2, hc], by simp [Φ, e2]⟩
      · exact ⟨d⁻¹ • e2 1 1, by simp [Φ, e2, hd], by simp [Φ, e2]⟩
    refine ⟨(y 0 - y 1 * Φ κ 0) • π + y 1 • κ, ?_⟩
    funext i
    fin_cases i
    · show Φ ((y 0 - y 1 * Φ κ 0) • π + y 1 • κ) 0 = y 0
      rw [map_add, map_smul, map_smul]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hπ0]; ring
    · show Φ ((y 0 - y 1 * Φ κ 0) • π + y 1 • κ) 1 = y 1
      rw [map_add, map_smul, map_smul]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hπ1, hκ]; ring
  have hdim := LinearMap.finrank_range_add_finrank_ker Φ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hdim
  have h4 : finrank F (Matrix (Fin 2) (Fin 2) F) = 4 := by rw [Module.finrank_matrix]; simp
  rw [h4, Module.finrank_fin_fun] at hdim
  refine N.card_le_of_mem_subspace (LinearMap.ker Φ) 2 (by omega) (by norm_num) S fun s hs => ?_
  rw [LinearMap.mem_ker]
  funext i; fin_cases i
  · simpa [Φ] using h2 s hs
  · simpa [Φ] using h1 s hs

end SmoothNodes

end OctonionRank
