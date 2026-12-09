import OctonionRank.LowerBound.SmoothJordanPencil

/-! The Jordan twist with `(D u)₀₀ = d₀₀ u₀₀ + e (u₀₁ + u₁₀)`, `e = σ + 1 ≠ 0`. At most one node
has `u₀₀ = 0`. On the others the two contractions give `(z + σ + d₀₀) u₀₀` and `(z + d₀₀ + 1) u₀₀`,
and the rank-one relation becomes a quartic equation for `z` with leading coefficient `κκ' ≠ 0`.
So at most four parameters occur. Three nodes at one parameter force all other parameters to
carry one node each (`jordan_class`), so at most `3 + 3` or `4 · 2` nodes have `u₀₀ ≠ 0`. -/

namespace OctonionRank

open Module Matrix Finset Polynomial

variable {F : Type*} [Field F]

namespace SmoothPairCore

variable (K : SmoothPairCore F)

/-- The case `(D e₀₁)₀₀ = (D e₁₀)₀₀ = σ + 1 ≠ 0` is impossible. -/
theorem jordan_false_ee [CharP F 2] [IsAlgClosed F] (hG : K.G = 1) (σ : F) (hσ : σ ≠ 0)
    (hH : K.H = !![σ, σ; 0, σ]) (he : σ + 1 ≠ 0) (h01 : K.D (e2 0 1) 0 0 = σ + 1)
    (h10 : K.D (e2 1 0) 0 0 = σ + 1) : False := by
  classical
  obtain ⟨-, -, -, h11, c5, c6, c7⟩ := K.jordan_coeffs hG σ hσ hH
  dsimp only at h11 c5 c6 c7
  set d00 := K.D (e2 0 0) 0 0 with hd00
  have hs : σ ^ 2 + σ ≠ 0 := by
    rw [show σ ^ 2 + σ = σ * (σ + 1) by ring]; exact mul_ne_zero hσ he
  have m01 : K.D (e2 0 1) 0 1 + K.D (e2 0 1) 1 0 = d00 + 1 := by
    have : (σ + 1) * (K.D (e2 0 1) 0 1 + K.D (e2 0 1) 1 0 + d00 + 1) = 0 := by
      rw [h01] at c5; linear_combination (norm := char2_ring) c5
    linear_combination (norm := char2_ring) (mul_eq_zero.mp this).resolve_left he
  have m10 : K.D (e2 1 0) 0 1 + K.D (e2 1 0) 1 0 = d00 + 1 := by
    have : (σ + 1) * (K.D (e2 1 0) 0 1 + K.D (e2 1 0) 1 0 + d00 + 1) = 0 := by
      rw [h10] at c6; linear_combination (norm := char2_ring) c6
    linear_combination (norm := char2_ring) (mul_eq_zero.mp this).resolve_left he
  have m11 : K.D (e2 1 1) 0 1 + K.D (e2 1 1) 1 0 = 0 := by
    have : (σ + 1) * (K.D (e2 1 1) 0 1 + K.D (e2 1 1) 1 0) = 0 := by
      rw [h01, h10] at c7; linear_combination (norm := char2_ring) c7
    exact (mul_eq_zero.mp this).resolve_left he
  have hD00 : ∀ u : Matrix (Fin 2) (Fin 2) F,
      K.D u 0 0 = d00 * u 0 0 + (σ + 1) * (u 0 1 + u 1 0) := by
    intro u; rw [K.D_entry u 0 0, h01, h10, h11, ← hd00]; ring
  set z : Fin 10 → F := fun t => K.r' t + σ * K.r t with hz
  have hn00 : ∀ t, K.D (K.N.u t) 0 0 = z t * K.N.u t 0 0 :=
    fun t => (K.jordan_node_apply hG σ hH t).1
  obtain ⟨κ, hκ⟩ := K.jordanL_eq hG σ hH
  obtain ⟨κ', hκ'⟩ := K.jordanM_eq hG σ hH
  have hL0 : ∀ u, K.jordanL u 0 = K.D u 0 0 + (σ + d00) * u 0 0 := by
    intro u
    simp only [jordanL, jordanX, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero]
    rw [h10, h11]
    linear_combination (norm := char2_ring) u 0 0 * m10 + u 0 1 * m11
  have hM0 : ∀ u, K.jordanM u 0 = K.D u 0 0 + (d00 + 1) * u 0 0 := by
    intro u
    simp only [jordanM, jordanY, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero]
    linear_combination u 0 0 * m01 + u 1 0 * m11
  have hκ0 : κ ≠ 0 := by
    intro h0
    have h1 : K.jordanL (e2 0 0) 0 = 0 := by rw [hκ, h0]; simp
    rw [hL0, ← hd00, e2_apply] at h1; simp at h1
    apply hσ; linear_combination (norm := char2_ring) h1
  have hκ0' : κ' ≠ 0 := by
    intro h0
    have h1 : K.jordanM (e2 0 0) 0 = 0 := by rw [hκ', h0]; simp
    rw [hM0, ← hd00, e2_apply] at h1; simp at h1
    exact one_ne_zero (by linear_combination (norm := char2_ring) h1)
  set k := κ * κ'
  have hk : k ≠ 0 := mul_ne_zero hκ0 hκ0'
  set s2 := σ ^ 2 + σ
  have hrel : ∀ t, K.N.u t 0 0 ≠ 0 →
      (z t + (σ + d00)) * (z t + (d00 + 1)) = k * (K.r t ^ 2 + K.r t) := by
    intro t ht
    have r1 := K.rk1 t 0 0
    have hl := congrFun (LinearMap.congr_fun hκ (K.N.u t)) 0
    have hm := congrFun (LinearMap.congr_fun hκ' (K.N.u t)) 0
    simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul] at hl hm
    rw [hL0, hn00] at hl
    rw [hM0, hn00] at hm
    have h2 : ((z t + (σ + d00)) * (z t + (d00 + 1)) - k * (K.r t ^ 2 + K.r t)) *
        K.N.u t 0 0 ^ 2 = 0 := by
      linear_combination (z t * K.N.u t 0 0 + (d00 + 1) * K.N.u t 0 0) * hl +
        κ * K.N.LP (K.N.u t) 0 * hm + k * r1
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right (pow_ne_zero 2 ht))
  -- the quartic
  set a := σ + d00
  set b := d00 + 1
  let P : F[X] := C k * X ^ 4 + C (k + k * s2 + s2 ^ 2) * X ^ 2 +
    C (k * s2 + s2 ^ 2 * (a + b)) * X + C (s2 ^ 2 * a * b)
  have hP4 : P.coeff 4 = k := by
    simp only [P, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
  have hP0 : P ≠ 0 := by intro h; rw [h, coeff_zero] at hP4; exact hk hP4.symm
  have hPdeg : P.natDegree ≤ 4 := by simp only [P]; compute_degree
  set Z := P.roots.toFinset
  have hZ : Z.card ≤ 4 :=
    (Multiset.toFinset_card_le _).trans ((card_roots' P).trans hPdeg)
  set S0 := univ.filter fun t => K.N.u t 0 0 ≠ 0 with hS0def
  have hmaps : ∀ t ∈ S0, z t ∈ Z := by
    intro t ht
    have ht0 := (mem_filter.mp ht).2
    rw [Multiset.mem_toFinset, mem_roots hP0, IsRoot.def]
    have h1 := hrel t ht0
    have h2 : z t ^ 2 + z t = s2 * K.r t := K.jordan_z_sq hG σ hH t
    simp only [P, eval_add, eval_mul, eval_C, eval_pow, eval_X]
    linear_combination (norm := char2_ring) s2 ^ 2 * h1 +
      k * (z t ^ 2 + z t + s2 * K.r t + s2) * h2
  -- at most one node with `u₀₀ = 0`
  have hS0 : 9 ≤ S0.card := by
    have hc : (univ.filter fun t => ¬ K.N.u t 0 0 ≠ 0).card ≤ 1 := by
      refine card_le_one.mpr fun x hx y hy => ?_
      have hrow : ∀ c ∈ univ.filter (fun t => ¬ K.N.u t 0 0 ≠ 0),
          Matrix.vecMul ![1, 0] (K.N.u c) = 0 := by
        intro c hc
        have h0 : K.N.u c 0 0 = 0 := by simpa using hc
        have h1 := hD00 (K.N.u c)
        rw [hn00, h0] at h1
        have h2 : K.N.u c 1 0 = K.N.u c 0 1 := by
          have : (σ + 1) * (K.N.u c 0 1 + K.N.u c 1 0) = 0 := by linear_combination -h1
          linear_combination (norm := char2_ring) (mul_eq_zero.mp this).resolve_left he
        have hd := K.N.det_zero c
        rw [Matrix.det_fin_two, h0, h2] at hd
        have h3 : K.N.u c 0 1 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
          (by linear_combination -hd)
        funext j; fin_cases j <;> simp [Matrix.vecMul, dotProduct, h0, h3]
      exact K.N.left_ker_unique ![1, 0] (by intro h; simpa using congrFun h 0) (hrow x hx)
        (hrow y hy)
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin 10)))
      (fun t => K.N.u t 0 0 ≠ 0)
    rw [← hS0def, card_univ, Fintype.card_fin] at this
    omega
  by_cases hbig : ∃ z0 ∈ Z, 3 ≤ (S0.filter fun t => z t = z0).card
  · obtain ⟨z0, hz0Z, hz0⟩ := hbig
    let ℓ := SmoothNodes.planeLin (d00 + z0) (σ + 1) (σ + 1) (0 : F)
    have hℓ3 : finrank F (LinearMap.ker ℓ) ≤ 3 :=
      SmoothNodes.finrank_ker_planeLin (Or.inr (Or.inl he))
    have hℓ : ∀ x, ℓ x = K.jordanB σ z0 x 0 0 := by
      intro x
      rw [jordanB_apply, jordanWlin_apply, hH, jordan_W]
      simp [ℓ, SmoothNodes.planeLin, hD00]; ring
    have hv : ℓ ((σ + 1)⁻¹ • e2 0 1) = 1 := by
      simp [ℓ, SmoothNodes.planeLin, e2, he]
    have hfib : ∀ z1 ∈ Z, z1 ≠ z0 → (S0.filter fun t => z t = z1).card ≤ 1 := by
      intro z1 _ hne
      refine card_le_one.mpr fun x hx y hy => ?_
      exact K.jordan_class hG σ hH hs z0 ℓ hℓ3 hℓ _ hv _ hz0
        (fun t ht => (mem_filter.mp ht).2) z1 hne (mem_filter.mp hx).2 (mem_filter.mp hy).2
    have hfib0 : (S0.filter fun t => z t = z0).card ≤ 3 := by
      refine K.N.card_le_of_mem_subspace (LinearMap.ker ℓ) 3 hℓ3 (by norm_num) _ ?_
      intro t ht
      rw [LinearMap.mem_ker, hℓ, ← (mem_filter.mp ht).2, K.jordanB_node hG σ hH hs t]
      rfl
    have hsum := card_eq_sum_card_fiberwise hmaps
    rw [← add_sum_erase Z _ hz0Z] at hsum
    have hrest : ∑ w ∈ Z.erase z0, (S0.filter fun t => z t = w).card ≤ (Z.erase z0).card := by
      rw [card_eq_sum_ones]
      exact sum_le_sum fun w hw => hfib w (mem_of_mem_erase hw) (ne_of_mem_erase hw)
    rw [card_erase_of_mem hz0Z] at hrest
    omega
  · push Not at hbig
    have := card_le_mul_card_image_of_maps_to hmaps 2 fun w hw => by
      have := hbig w hw; omega
    omega

end SmoothPairCore

end OctonionRank
