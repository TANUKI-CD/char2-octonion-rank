import OctonionRank.LowerBound.SmoothJordanCount

/-! The subcases `(D u)₀₀ = d₀₀ u₀₀ + e u₀₁` and `(D u)₀₀ = d₀₀ u₀₀ + e u₁₀` of the Jordan twist,
`e = σ + 1 ≠ 0`. In the first, `z = d₀₀ + e y` in affine coordinates `y = u₀₁/u₀₀`,
`x = u₁₀/u₀₀`; distinct nodes have distinct `y`. The `(0,1)` orientation equation and the rank-one
relation with the `(1,3)` contraction give the hypotheses of `jordan_poly_count`, so at most eight
nodes have `u₀₀ ≠ 0`, and at most one has `u₀₀ = 0`. The second subcase is the mirror image,
using the `(1,0)` equation and the `(3,1)` contraction. -/

namespace OctonionRank

open Module Matrix Finset

variable {F : Type*} [Field F]

/-- Affine coordinates of a rank-one matrix with nonzero corner. -/
theorem affine_coords (u : Matrix (Fin 2) (Fin 2) F) (hu : u.det = 0) (h0 : u 0 0 ≠ 0) :
    u 0 1 = u 0 1 / u 0 0 * u 0 0 ∧ u 1 0 = u 1 0 / u 0 0 * u 0 0 ∧
      u 1 1 = u 1 0 / u 0 0 * (u 0 1 / u 0 0) * u 0 0 := by
  rw [Matrix.det_fin_two] at hu
  refine ⟨by field_simp, by field_simp, ?_⟩
  field_simp
  linear_combination hu

namespace SmoothPairCore

variable (K : SmoothPairCore F)

/-- The case `(D e₀₁)₀₀ = σ + 1 ≠ 0`, `(D e₁₀)₀₀ = 0` is impossible. -/
theorem jordan_false_e0 [CharP F 2] [IsAlgClosed F] (hG : K.G = 1) (σ : F) (hσ : σ ≠ 0)
    (hH : K.H = !![σ, σ; 0, σ]) (he : σ + 1 ≠ 0) (h01 : K.D (e2 0 1) 0 0 = σ + 1)
    (h10 : K.D (e2 1 0) 0 0 = 0) : False := by
  classical
  obtain ⟨-, -, -, h11, c5, -, c7⟩ := K.jordan_coeffs hG σ hσ hH
  dsimp only at h11 c5 c7
  set d00 := K.D (e2 0 0) 0 0 with hd00
  have m01 : K.D (e2 0 1) 0 1 + K.D (e2 0 1) 1 0 = d00 + 1 := by
    have : (σ + 1) * (K.D (e2 0 1) 0 1 + K.D (e2 0 1) 1 0 + d00 + 1) = 0 := by
      rw [h01] at c5; linear_combination (norm := char2_ring) c5
    linear_combination (norm := char2_ring) (mul_eq_zero.mp this).resolve_left he
  have m11 : K.D (e2 1 1) 0 1 + K.D (e2 1 1) 1 0 = σ + 1 := by
    have : (σ + 1) * (K.D (e2 1 1) 0 1 + K.D (e2 1 1) 1 0 + (σ + 1)) = 0 := by
      rw [h01, h10] at c7; linear_combination (norm := char2_ring) c7
    linear_combination (norm := char2_ring) (mul_eq_zero.mp this).resolve_left he
  have hD00 : ∀ u : Matrix (Fin 2) (Fin 2) F, K.D u 0 0 = d00 * u 0 0 + (σ + 1) * u 0 1 := by
    intro u; rw [K.D_entry u 0 0, h01, h10, h11, ← hd00]; ring
  obtain ⟨κ', hκ'⟩ := K.jordanM_eq hG σ hH
  have hM0 : ∀ u, K.jordanM u 0 = K.D u 0 0 + (d00 + 1) * u 0 0 + (σ + 1) * u 1 0 := by
    intro u
    simp only [jordanM, jordanY, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero]
    linear_combination u 0 0 * m01 + u 1 0 * m11
  have hκ0' : κ' ≠ 0 := by
    intro h0
    have h1 : K.jordanM (e2 0 0) 0 = 0 := by rw [hκ', h0]; simp
    rw [hM0, ← hd00] at h1; simp [e2_apply] at h1
    exact one_ne_zero (by linear_combination (norm := char2_ring) h1)
  set S0 := univ.filter fun t => K.N.u t 0 0 ≠ 0 with hS0def
  have hS0 : 9 ≤ S0.card := by
    have hc : (univ.filter fun t => ¬ K.N.u t 0 0 ≠ 0).card ≤ 1 := by
      refine card_le_one.mpr fun x hx y hy => ?_
      have hrow : ∀ c ∈ univ.filter (fun t => ¬ K.N.u t 0 0 ≠ 0),
          Matrix.vecMul ![1, 0] (K.N.u c) = 0 := by
        intro c hc
        have h0 : K.N.u c 0 0 = 0 := by simpa using hc
        have h1 := hD00 (K.N.u c)
        rw [(K.jordan_node_apply hG σ hH c).1, h0] at h1
        have h3 : K.N.u c 0 1 = 0 := by
          have : (σ + 1) * K.N.u c 0 1 = 0 := by linear_combination -h1
          exact (mul_eq_zero.mp this).resolve_left he
        funext j; fin_cases j <;> simp [Matrix.vecMul, dotProduct, h0, h3]
      exact K.N.left_ker_unique ![1, 0] (by intro h; simpa using congrFun h 0) (hrow x hx)
        (hrow y hy)
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin 10)))
      (fun t => K.N.u t 0 0 ≠ 0)
    rw [← hS0def, card_univ, Fintype.card_fin] at this
    omega
  set y : Fin 10 → F := fun t => K.N.u t 0 1 / K.N.u t 0 0 with hydef
  set x : Fin 10 → F := fun t => K.N.u t 1 0 / K.N.u t 0 0 with hxdef
  set c0 := (d00 ^ 2 + d00) * (σ + 1)⁻¹ with hc0def
  have hc0 : (σ + 1) * c0 = d00 ^ 2 + d00 := by
    rw [hc0def, mul_comm, mul_assoc, inv_mul_cancel₀ he, mul_one]
  -- normalized data at a node with `u₀₀ ≠ 0`
  have norm : ∀ t ∈ S0, K.N.u t 0 1 = y t * K.N.u t 0 0 ∧ K.N.u t 1 0 = x t * K.N.u t 0 0 ∧
      K.N.u t 1 1 = x t * y t * K.N.u t 0 0 ∧ K.r' t + σ * K.r t = d00 + (σ + 1) * y t ∧
      σ * K.r t = c0 + y t + (σ + 1) * y t ^ 2 := by
    intro t ht
    have hU := (mem_filter.mp ht).2
    obtain ⟨hy, hx, hxy⟩ := affine_coords (K.N.u t) (K.N.det_zero t) hU
    have hz : K.r' t + σ * K.r t = d00 + (σ + 1) * y t := by
      have h1 := hD00 (K.N.u t)
      rw [(K.jordan_node_apply hG σ hH t).1, hy] at h1
      have : (K.r' t + σ * K.r t - (d00 + (σ + 1) * y t)) * K.N.u t 0 0 = 0 := by
        linear_combination h1
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hU)
    refine ⟨hy, hx, hxy, hz, ?_⟩
    have zsq := K.jordan_z_sq hG σ hH t
    rw [hz] at zsq
    have : (σ + 1) * (σ * K.r t - (c0 + y t + (σ + 1) * y t ^ 2)) = 0 := by
      linear_combination (norm := char2_ring) zsq + hc0
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left he)
  have hinj : ∀ s ∈ S0, ∀ t ∈ S0, y s = y t → s = t := by
    intro s hs t ht hst
    have hw : ∀ c ∈ S0, (K.N.u c).mulVec ![y c, 1] = 0 := by
      intro c hc
      obtain ⟨hy, hx, hxy, -, -⟩ := norm c hc
      funext j; fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · rw [hy]; char2_ring
      · rw [hxy, hx]; char2_ring
    have h2 := hw t ht
    rw [← hst] at h2
    exact K.N.right_ker_unique ![y s, 1] (by intro h; simpa using congrFun h 1) (hw s hs) h2
  have hA : ∀ t ∈ S0, (K.D (e2 0 0) 0 1 + c0) + (K.D (e2 0 1) 0 1 + d00 + 1 + c0) * y t +
      1 * y t ^ 2 + (σ + 1) * y t ^ 3 + x t * ((K.D (e2 1 0) 0 1 + c0) +
        (K.D (e2 1 1) 0 1 + 1) * y t + (σ + 1) * y t ^ 2) = 0 := by
    intro t ht
    have hU := (mem_filter.mp ht).2
    obtain ⟨hy, hx, hxy, hz, hr⟩ := norm t ht
    have n01 := (K.jordan_node_apply hG σ hH t).2.1
    have E01 := K.D_entry (K.N.u t) 0 1
    rw [hy, hx] at n01
    rw [hy, hx, hxy] at E01
    rw [hz] at n01
    have : K.N.u t 0 0 * ((K.D (e2 0 0) 0 1 + c0) + (K.D (e2 0 1) 0 1 + d00 + 1 + c0) * y t +
        1 * y t ^ 2 + (σ + 1) * y t ^ 3 + x t * ((K.D (e2 1 0) 0 1 + c0) +
          (K.D (e2 1 1) 0 1 + 1) * y t + (σ + 1) * y t ^ 2)) = 0 := by
      linear_combination (norm := char2_ring) E01 - n01 +
        K.N.u t 0 0 * (1 + y t + x t) * hr
    exact (mul_eq_zero.mp this).resolve_left hU
  have hB : ∀ t ∈ S0, (K.N.LP (e2 0 0) 0 + K.N.LP (e2 0 1) 0 * y t + K.N.LP (e2 1 0) 0 * x t +
      K.N.LP (e2 1 1) 0 * x t * y t) * (1 + (σ + 1) * y t + (σ + 1) * x t) =
        κ' * (K.r t ^ 2 + K.r t) := by
    intro t ht
    have hU := (mem_filter.mp ht).2
    obtain ⟨hy, hx, hxy, hz, -⟩ := norm t ht
    have hLP : K.N.LP (K.N.u t) 0 = K.N.u t 0 0 * (K.N.LP (e2 0 0) 0 +
        K.N.LP (e2 0 1) 0 * y t + K.N.LP (e2 1 0) 0 * x t + K.N.LP (e2 1 1) 0 * x t * y t) := by
      rw [lin_mat2 K.N.LP (K.N.u t)]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hy, hx, hxy]; ring
    have hMv : κ' * K.N.LQ (K.N.u t) 0 =
        K.N.u t 0 0 * (1 + (σ + 1) * y t + (σ + 1) * x t) := by
      have hm := congrFun (LinearMap.congr_fun hκ' (K.N.u t)) 0
      simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul] at hm
      rw [← hm, hM0, (K.jordan_node_apply hG σ hH t).1, hz, hx]
      char2_ring
    have key : K.N.u t 0 0 ^ 2 * ((K.N.LP (e2 0 0) 0 + K.N.LP (e2 0 1) 0 * y t +
        K.N.LP (e2 1 0) 0 * x t + K.N.LP (e2 1 1) 0 * x t * y t) *
          (1 + (σ + 1) * y t + (σ + 1) * x t)) =
        K.N.u t 0 0 ^ 2 * (κ' * (K.r t ^ 2 + K.r t)) := by
      have r1 := K.rk1 t 0 0
      linear_combination (K.N.u t 0 0 * (K.N.LP (e2 0 0) 0 + K.N.LP (e2 0 1) 0 * y t +
        K.N.LP (e2 1 0) 0 * x t + K.N.LP (e2 1 1) 0 * x t * y t)) * hMv.symm -
        κ' * K.N.LQ (K.N.u t) 0 * hLP + κ' * r1
    exact mul_left_cancel₀ (pow_ne_zero 2 hU) key
  have hr : ∀ t ∈ S0, σ * K.r t = c0 + y t + (σ + 1) * y t ^ 2 := fun t ht => (norm t ht).2.2.2.2
  have := jordan_poly_count he hσ hκ0' S0 y x K.r hinj hA hr hB
  omega

end SmoothPairCore

end OctonionRank
