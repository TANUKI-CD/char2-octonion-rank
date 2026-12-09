import OctonionRank.LowerBound.SmoothJordanEZ

/-! The subcase `(D u)₀₀ = d₀₀ u₀₀ + e u₁₀`, `e = σ + 1 ≠ 0`, of the Jordan twist, the mirror
image of `jordan_false_e0`: now `z = d₀₀ + e x` with `x = u₁₀/u₀₀`, distinct nodes have distinct
`x`, and we use the `(1,0)` orientation equation and the `(3,1)` contraction. -/

namespace OctonionRank

open Module Matrix Finset

variable {F : Type*} [Field F]

namespace SmoothPairCore

variable (K : SmoothPairCore F)

/-- The case `(D e₀₁)₀₀ = 0`, `(D e₁₀)₀₀ = σ + 1 ≠ 0` is impossible. -/
theorem jordan_false_0e [CharP F 2] [IsAlgClosed F] (hG : K.G = 1) (σ : F) (hσ : σ ≠ 0)
    (hH : K.H = !![σ, σ; 0, σ]) (he : σ + 1 ≠ 0) (h01 : K.D (e2 0 1) 0 0 = 0)
    (h10 : K.D (e2 1 0) 0 0 = σ + 1) : False := by
  classical
  obtain ⟨-, -, -, h11, -, c6, c7⟩ := K.jordan_coeffs hG σ hσ hH
  dsimp only at h11 c6 c7
  set d00 := K.D (e2 0 0) 0 0 with hd00
  have m10 : K.D (e2 1 0) 0 1 + K.D (e2 1 0) 1 0 = d00 + 1 := by
    have : (σ + 1) * (K.D (e2 1 0) 0 1 + K.D (e2 1 0) 1 0 + d00 + 1) = 0 := by
      rw [h10] at c6; linear_combination (norm := char2_ring) c6
    linear_combination (norm := char2_ring) (mul_eq_zero.mp this).resolve_left he
  have m11 : K.D (e2 1 1) 0 1 + K.D (e2 1 1) 1 0 = σ + 1 := by
    have : (σ + 1) * (K.D (e2 1 1) 0 1 + K.D (e2 1 1) 1 0 + (σ + 1)) = 0 := by
      rw [h01, h10] at c7; linear_combination (norm := char2_ring) c7
    linear_combination (norm := char2_ring) (mul_eq_zero.mp this).resolve_left he
  have hD00 : ∀ u : Matrix (Fin 2) (Fin 2) F, K.D u 0 0 = d00 * u 0 0 + (σ + 1) * u 1 0 := by
    intro u; rw [K.D_entry u 0 0, h01, h10, h11, ← hd00]; ring
  obtain ⟨κ, hκ⟩ := K.jordanL_eq hG σ hH
  have hL0 : ∀ u, K.jordanL u 0 = K.D u 0 0 + (σ + d00) * u 0 0 + (σ + 1) * u 0 1 := by
    intro u
    simp only [jordanL, jordanX, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero]
    rw [h10, h11]
    linear_combination (norm := char2_ring) u 0 0 * m10 + u 0 1 * m11
  have hκ0 : κ ≠ 0 := by
    intro h0
    have h1 : K.jordanL (e2 0 0) 0 = 0 := by rw [hκ, h0]; simp
    rw [hL0, ← hd00] at h1; simp [e2_apply] at h1
    apply hσ; linear_combination (norm := char2_ring) h1
  set S0 := univ.filter fun t => K.N.u t 0 0 ≠ 0 with hS0def
  have hS0 : 9 ≤ S0.card := by
    have hc : (univ.filter fun t => ¬ K.N.u t 0 0 ≠ 0).card ≤ 1 := by
      refine card_le_one.mpr fun x hx y hy => ?_
      have hcol : ∀ c ∈ univ.filter (fun t => ¬ K.N.u t 0 0 ≠ 0),
          (K.N.u c).mulVec ![1, 0] = 0 := by
        intro c hc
        have h0 : K.N.u c 0 0 = 0 := by simpa using hc
        have h1 := hD00 (K.N.u c)
        rw [(K.jordan_node_apply hG σ hH c).1, h0] at h1
        have h3 : K.N.u c 1 0 = 0 := by
          have : (σ + 1) * K.N.u c 1 0 = 0 := by linear_combination -h1
          exact (mul_eq_zero.mp this).resolve_left he
        funext j; fin_cases j <;> simp [Matrix.mulVec, dotProduct, h0, h3]
      exact K.N.right_ker_unique ![1, 0] (by intro h; simpa using congrFun h 0) (hcol x hx)
        (hcol y hy)
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin 10)))
      (fun t => K.N.u t 0 0 ≠ 0)
    rw [← hS0def, card_univ, Fintype.card_fin] at this
    omega
  set y : Fin 10 → F := fun t => K.N.u t 0 1 / K.N.u t 0 0 with hydef
  set x : Fin 10 → F := fun t => K.N.u t 1 0 / K.N.u t 0 0 with hxdef
  set c0 := (d00 ^ 2 + d00) * (σ + 1)⁻¹ with hc0def
  have hc0 : (σ + 1) * c0 = d00 ^ 2 + d00 := by
    rw [hc0def, mul_comm, mul_assoc, inv_mul_cancel₀ he, mul_one]
  have norm : ∀ t ∈ S0, K.N.u t 0 1 = y t * K.N.u t 0 0 ∧ K.N.u t 1 0 = x t * K.N.u t 0 0 ∧
      K.N.u t 1 1 = x t * y t * K.N.u t 0 0 ∧ K.r' t + σ * K.r t = d00 + (σ + 1) * x t ∧
      σ * K.r t = c0 + x t + (σ + 1) * x t ^ 2 := by
    intro t ht
    have hU := (mem_filter.mp ht).2
    obtain ⟨hy, hx, hxy⟩ := affine_coords (K.N.u t) (K.N.det_zero t) hU
    have hz : K.r' t + σ * K.r t = d00 + (σ + 1) * x t := by
      have h1 := hD00 (K.N.u t)
      rw [(K.jordan_node_apply hG σ hH t).1, hx] at h1
      have : (K.r' t + σ * K.r t - (d00 + (σ + 1) * x t)) * K.N.u t 0 0 = 0 := by
        linear_combination h1
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hU)
    refine ⟨hy, hx, hxy, hz, ?_⟩
    have zsq := K.jordan_z_sq hG σ hH t
    rw [hz] at zsq
    have : (σ + 1) * (σ * K.r t - (c0 + x t + (σ + 1) * x t ^ 2)) = 0 := by
      linear_combination (norm := char2_ring) zsq + hc0
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left he)
  have hinj : ∀ s ∈ S0, ∀ t ∈ S0, x s = x t → s = t := by
    intro s hs t ht hst
    have hv : ∀ c ∈ S0, Matrix.vecMul ![x c, 1] (K.N.u c) = 0 := by
      intro c hc
      obtain ⟨hy, hx, hxy, -, -⟩ := norm c hc
      funext j; fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
      · rw [hx]; char2_ring
      · rw [hxy, hy]; char2_ring
    have h2 := hv t ht
    rw [← hst] at h2
    exact K.N.left_ker_unique ![x s, 1] (by intro h; simpa using congrFun h 1) (hv s hs) h2
  have hA : ∀ t ∈ S0, K.D (e2 0 0) 1 0 + (K.D (e2 1 0) 1 0 + d00 + c0) * x t +
      σ * x t ^ 2 + (σ + 1) * x t ^ 3 + y t * ((K.D (e2 0 1) 1 0 + c0) +
        (K.D (e2 1 1) 1 0 + 1) * x t + (σ + 1) * x t ^ 2) = 0 := by
    intro t ht
    have hU := (mem_filter.mp ht).2
    obtain ⟨hy, hx, hxy, hz, hr⟩ := norm t ht
    have n10 := (K.jordan_node_apply hG σ hH t).2.2.1
    have E10 := K.D_entry (K.N.u t) 1 0
    rw [hy, hx] at n10
    rw [hy, hx, hxy] at E10
    rw [hz] at n10
    have : K.N.u t 0 0 * (K.D (e2 0 0) 1 0 + (K.D (e2 1 0) 1 0 + d00 + c0) * x t +
        σ * x t ^ 2 + (σ + 1) * x t ^ 3 + y t * ((K.D (e2 0 1) 1 0 + c0) +
          (K.D (e2 1 1) 1 0 + 1) * x t + (σ + 1) * x t ^ 2)) = 0 := by
      linear_combination (norm := char2_ring) E10 - n10 +
        K.N.u t 0 0 * (y t + x t) * hr
    exact (mul_eq_zero.mp this).resolve_left hU
  have hB : ∀ t ∈ S0, (K.N.LQ (e2 0 0) 0 + K.N.LQ (e2 1 0) 0 * x t + K.N.LQ (e2 0 1) 0 * y t +
      K.N.LQ (e2 1 1) 0 * y t * x t) * (σ + (σ + 1) * x t + (σ + 1) * y t) =
        κ * (K.r t ^ 2 + K.r t) := by
    intro t ht
    have hU := (mem_filter.mp ht).2
    obtain ⟨hy, hx, hxy, hz, -⟩ := norm t ht
    have hLQ : K.N.LQ (K.N.u t) 0 = K.N.u t 0 0 * (K.N.LQ (e2 0 0) 0 +
        K.N.LQ (e2 1 0) 0 * x t + K.N.LQ (e2 0 1) 0 * y t + K.N.LQ (e2 1 1) 0 * y t * x t) := by
      rw [lin_mat2 K.N.LQ (K.N.u t)]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hy, hx, hxy]; ring
    have hLv : κ * K.N.LP (K.N.u t) 0 =
        K.N.u t 0 0 * (σ + (σ + 1) * x t + (σ + 1) * y t) := by
      have hl := congrFun (LinearMap.congr_fun hκ (K.N.u t)) 0
      simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul] at hl
      rw [← hl, hL0, (K.jordan_node_apply hG σ hH t).1, hz, hy]
      char2_ring
    have key : K.N.u t 0 0 ^ 2 * ((K.N.LQ (e2 0 0) 0 + K.N.LQ (e2 1 0) 0 * x t +
        K.N.LQ (e2 0 1) 0 * y t + K.N.LQ (e2 1 1) 0 * y t * x t) *
          (σ + (σ + 1) * x t + (σ + 1) * y t)) =
        K.N.u t 0 0 ^ 2 * (κ * (K.r t ^ 2 + K.r t)) := by
      have r1 := K.rk1 t 0 0
      linear_combination (K.N.u t 0 0 * (K.N.LQ (e2 0 0) 0 + K.N.LQ (e2 1 0) 0 * x t +
        K.N.LQ (e2 0 1) 0 * y t + K.N.LQ (e2 1 1) 0 * y t * x t)) * hLv.symm -
        κ * K.N.LP (K.N.u t) 0 * hLQ + κ * r1
    exact mul_left_cancel₀ (pow_ne_zero 2 hU) key
  have hr : ∀ t ∈ S0, σ * K.r t = c0 + x t + (σ + 1) * x t ^ 2 :=
    fun t ht => (norm t ht).2.2.2.2
  have := jordan_poly_count he hσ hκ0 S0 x y K.r hinj hA hr hB
  omega

end SmoothPairCore

end OctonionRank
