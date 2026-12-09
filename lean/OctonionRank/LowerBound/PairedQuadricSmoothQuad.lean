import OctonionRank.LowerBound.PairedQuadricCFCurve

/-! The Segre quadric is the only quadric through the ten nodes of a smooth side (the auditor's
degree-eight argument: a `(2,2)` form restricted to the graph of the `(3,1)` equation has degree
eight, vanishes at ten distinct parameters, hence vanishes; coprimality then kills it). -/

namespace OctonionRank

open Module Matrix Polynomial Finset

variable {F : Type*} [Field F]

/-- A bilinear form on `2 × 2` matrices in coordinates. -/
theorem bilin_mat2 (Bq : Matrix (Fin 2) (Fin 2) F →ₗ[F] Matrix (Fin 2) (Fin 2) F →ₗ[F] F)
    (u : Matrix (Fin 2) (Fin 2) F) :
    Bq u u = ∑ a : Fin 2 × Fin 2, ∑ b : Fin 2 × Fin 2,
      u a.1 a.2 * u b.1 b.2 * Bq (e2 a.1 a.2) (e2 b.1 b.2) := by
  conv_lhs => rw [mat2_decomp u]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

/-- Three quadratic coefficients with `Φ₁² K₀ + Φ₁Φ₀ K₁ + Φ₀² K₂ = 0` vanish. -/
theorem quad_coprime_zero {Φ₀ Φ₁ K₀ K₁ K₂ : F[X]} (hcop : IsCoprime Φ₀ Φ₁)
    (htop : Φ₀.natDegree = 3 ∨ Φ₁.natDegree = 3) (h0 : K₀.natDegree ≤ 2) (h1 : K₁.natDegree ≤ 2)
    (h2 : K₂.natDegree ≤ 2) (h : Φ₁ ^ 2 * K₀ + Φ₁ * Φ₀ * K₁ + Φ₀ ^ 2 * K₂ = 0) :
    K₀ = 0 ∧ K₁ = 0 ∧ K₂ = 0 := by
  have small : ∀ {P K : F[X]}, P.natDegree = 3 → K.natDegree ≤ 2 → P ∣ K → K = 0 := by
    intro P K hP hK hdvd
    by_contra hK0
    have := natDegree_le_of_dvd hdvd hK0
    omega
  rcases htop with hd | hd
  · have hne : Φ₀ ≠ 0 := by intro h0; rw [h0] at hd; simp at hd
    have hK₀ : K₀ = 0 := by
      apply small hd h0
      have : Φ₀ ∣ Φ₁ ^ 2 * K₀ := ⟨-(Φ₁ * K₁ + Φ₀ * K₂), by linear_combination h⟩
      exact (hcop.pow_right (n := 2)).dvd_of_dvd_mul_left this
    rw [hK₀] at h
    have h' : Φ₀ * (Φ₁ * K₁ + Φ₀ * K₂) = 0 := by linear_combination h
    have h'' := (mul_eq_zero.mp h').resolve_left hne
    have hK₁ : K₁ = 0 := by
      apply small hd h1
      exact hcop.dvd_of_dvd_mul_left ⟨-K₂, by linear_combination h''⟩
    rw [hK₁] at h''
    have hK₂ : K₂ = 0 := by
      have : Φ₀ * K₂ = 0 := by linear_combination h''
      exact (mul_eq_zero.mp this).resolve_left hne
    exact ⟨hK₀, hK₁, hK₂⟩
  · have hne : Φ₁ ≠ 0 := by intro h0; rw [h0] at hd; simp at hd
    have hK₂ : K₂ = 0 := by
      apply small hd h2
      have : Φ₁ ∣ Φ₀ ^ 2 * K₂ := ⟨-(Φ₁ * K₀ + Φ₀ * K₁), by linear_combination h⟩
      exact (hcop.symm.pow_right (n := 2)).dvd_of_dvd_mul_left this
    rw [hK₂] at h
    have h' : Φ₁ * (Φ₁ * K₀ + Φ₀ * K₁) = 0 := by linear_combination h
    have h'' := (mul_eq_zero.mp h').resolve_left hne
    have hK₁ : K₁ = 0 := by
      apply small hd h1
      exact hcop.symm.dvd_of_dvd_mul_left ⟨-K₀, by linear_combination h''⟩
    rw [hK₁] at h''
    have hK₀ : K₀ = 0 := by
      have : Φ₁ * K₀ = 0 := by linear_combination h''
      exact (mul_eq_zero.mp this).resolve_left hne
    exact ⟨hK₀, hK₁, hK₂⟩

namespace SmoothNodes

variable (N : SmoothNodes F)

/-- Uniqueness of the quadric through the nodes: a quadratic form vanishing at the ten nodes of a
smooth side is a multiple of the determinant. -/
theorem unique22 [CharP F 2] [IsAlgClosed F] (hc : N.IsChart)
    (Bq : Matrix (Fin 2) (Fin 2) F →ₗ[F] Matrix (Fin 2) (Fin 2) F →ₗ[F] F)
    (h : ∀ t, Bq (N.u t) (N.u t) = 0) : ∃ ρ : F, ∀ u, Bq u u = ρ * u.det := by
  obtain ⟨hcop, hinj⟩ := N.graph hc
  set b := fun (i j k l : Fin 2) => Bq (e2 i j) (e2 k l) with hb
  let K₀ : F[X] := C (b 0 0 0 0) + C (b 0 0 1 0 + b 1 0 0 0) * X + C (b 1 0 1 0) * X ^ 2
  let K₂ : F[X] := C (b 0 1 0 1) + C (b 0 1 1 1 + b 1 1 0 1) * X + C (b 1 1 1 1) * X ^ 2
  let K₁ : F[X] := C (b 0 0 0 1 + b 0 1 0 0) +
    C (b 0 0 1 1 + b 1 1 0 0 + b 1 0 0 1 + b 0 1 1 0) * X + C (b 1 0 1 1 + b 1 1 1 0) * X ^ 2
  have hq : ∀ (x q₀ q₁ : F), Bq !![q₀, q₁; x * q₀, x * q₁] !![q₀, q₁; x * q₀, x * q₁] =
      q₀ ^ 2 * K₀.eval x + q₀ * q₁ * K₁.eval x + q₁ ^ 2 * K₂.eval x := by
    intro x q₀ q₁
    rw [bilin_mat2]
    simp [Fintype.sum_prod_type, Fin.sum_univ_two, K₀, K₁, K₂, hb]
    ring
  have hP : (N.phi 1) ^ 2 * K₀ + (N.phi 1) * (N.phi 0) * K₁ + (N.phi 0) ^ 2 * K₂ = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hinj
    · intro t
      have ht := h t
      have hk := N.node_scale_ne hc t
      set κ := N.u t 0 0 / (N.phi 1).eval (N.nx t)
      have hu : N.u t = κ • N.curveMat (N.nx t) := N.node_on_curve hc t
      rw [hu] at ht
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at ht
      have h0 := (mul_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left hk)).resolve_left hk
      have hcm : N.curveMat (N.nx t) = !![(N.phi 1).eval (N.nx t), (N.phi 0).eval (N.nx t);
          N.nx t * (N.phi 1).eval (N.nx t), N.nx t * (N.phi 0).eval (N.nx t)] := rfl
      rw [hcm, hq] at h0
      simp only [eval_add, eval_mul, eval_pow]
      linear_combination h0
    · have hK : ∀ K : F[X], K.natDegree ≤ 2 → ∀ P Q : F[X], P.natDegree ≤ 3 → Q.natDegree ≤ 3 →
          (P * Q * K).natDegree ≤ 8 := by
        intro K hK P Q hP hQ
        exact natDegree_mul_le.trans (by have := natDegree_mul_le (p := P) (q := Q); omega)
      have d0 : K₀.natDegree ≤ 2 := by simp only [K₀]; compute_degree!
      have d1 : K₁.natDegree ≤ 2 := by simp only [K₁]; compute_degree!
      have d2 : K₂.natDegree ≤ 2 := by simp only [K₂]; compute_degree!
      have p0 := N.phi_natDegree 0; have p1 := N.phi_natDegree 1
      have : ((N.phi 1) ^ 2 * K₀ + (N.phi 1) * (N.phi 0) * K₁ + (N.phi 0) ^ 2 * K₂).natDegree ≤ 8 := by
        refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)
        · rw [sq]; exact hK _ d0 _ _ p1 p1
        · exact hK _ d1 _ _ p1 p0
        · rw [sq]; exact hK _ d2 _ _ p0 p0
      simp; omega
  have htop : (N.phi 0).natDegree = 3 ∨ (N.phi 1).natDegree = 3 := by
    rcases hc.topP with h' | h'
    · left
      have : (N.phi 0).coeff 3 ≠ 0 := by rw [(N.phi_coeff 0).2.2.2]; exact h'
      exact le_antisymm (N.phi_natDegree 0) (le_natDegree_of_ne_zero this)
    · right
      have : (N.phi 1).coeff 3 ≠ 0 := by rw [(N.phi_coeff 1).2.2.2]; exact h'
      exact le_antisymm (N.phi_natDegree 1) (le_natDegree_of_ne_zero this)
  have d0 : K₀.natDegree ≤ 2 := by simp only [K₀]; compute_degree!
  have d1 : K₁.natDegree ≤ 2 := by simp only [K₁]; compute_degree!
  have d2 : K₂.natDegree ≤ 2 := by simp only [K₂]; compute_degree!
  obtain ⟨z0, z1, z2⟩ := quad_coprime_zero hcop htop d0 d1 d2 hP
  have c (K : F[X]) (hK : K = 0) (n : ℕ) : K.coeff n = 0 := by rw [hK, coeff_zero]
  have a0 := c _ z0 0; have a1 := c _ z0 1; have a2 := c _ z0 2
  have b0 := c _ z1 0; have b1 := c _ z1 1; have b2 := c _ z1 2
  have c0 := c _ z2 0; have c1 := c _ z2 1; have c2 := c _ z2 2
  simp [K₀, K₁, K₂, coeff_X, coeff_X_pow, add_mul, coeff_add, coeff_C_mul_X_pow] at a0 a1 a2 b0 b1 b2 c0 c1 c2
  refine ⟨b 0 0 1 1 + b 1 1 0 0, fun u => ?_⟩
  rw [bilin_mat2, Matrix.det_fin_two]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [hb] at *
  linear_combination (norm := char2_ring) u 0 0 ^ 2 * a0 + u 0 0 * u 1 0 * a1 + u 1 0 ^ 2 * a2 +
    u 0 0 * u 0 1 * b0 + u 1 0 * u 0 1 * b1 + u 1 0 * u 1 1 * b2 + u 0 1 ^ 2 * c0 +
    u 0 1 * u 1 1 * c1 + u 1 1 ^ 2 * c2

end SmoothNodes

end OctonionRank
