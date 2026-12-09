import OctonionRank.LowerBound.SmoothJordanZero

/-! The quadratic pencil `B(w) = D + w + c(w) W`, `c(w) = (w² + w)/(σ² + σ)`, of the Jordan twist. Every node lies in the kernel of
`B(z)` at its own parameter. If three nodes share a parameter `z₀` and lie on a hyperplane `ℓ`,
then `B(z₀)` vanishes on that hyperplane, and every other parameter carries at most one node. -/

namespace OctonionRank

open Module Matrix Finset

variable {F : Type*} [Field F]

namespace SmoothNodes

variable (N : SmoothNodes F)

/-- A linear map vanishing at three nodes of a hyperplane vanishes on the hyperplane. -/
theorem vanish_on_ker {X : Type*} [AddCommGroup X] [Module F X]
    (ℓ : Matrix (Fin 2) (Fin 2) F →ₗ[F] F) (hℓ : finrank F (LinearMap.ker ℓ) ≤ 3)
    (Φ : Matrix (Fin 2) (Fin 2) F →ₗ[F] X) (S : Finset (Fin 10)) (hS : 3 ≤ S.card)
    (h1 : ∀ t ∈ S, ℓ (N.u t) = 0) (h2 : ∀ t ∈ S, Φ (N.u t) = 0)
    (x : Matrix (Fin 2) (Fin 2) F) (hx : ℓ x = 0) : Φ x = 0 := by
  by_contra hne
  have hlt : LinearMap.ker ℓ ⊓ LinearMap.ker Φ < LinearMap.ker ℓ := by
    refine lt_of_le_of_ne inf_le_left fun h => hne ?_
    have hx' : x ∈ LinearMap.ker ℓ ⊓ LinearMap.ker Φ := by
      rw [h]; exact LinearMap.mem_ker.mpr hx
    exact LinearMap.mem_ker.mp (Submodule.mem_inf.mp hx').2
  have h3 := Submodule.finrank_lt_finrank_of_lt hlt
  have hc := N.card_le_of_mem_subspace (LinearMap.ker ℓ ⊓ LinearMap.ker Φ) 2 (by omega)
    (by norm_num) S fun t ht => Submodule.mem_inf.mpr ⟨LinearMap.mem_ker.mpr (h1 t ht),
      LinearMap.mem_ker.mpr (h2 t ht)⟩
  omega

end SmoothNodes

namespace SmoothPairCore

variable (K : SmoothPairCore F)

/-- The operator `W u = uᵀ H + σ u` as a linear map. -/
def jordanWlin (σ : F) : Matrix (Fin 2) (Fin 2) F →ₗ[F] Matrix (Fin 2) (Fin 2) F where
  toFun u := uᵀ * K.H + σ • u
  map_add' u v := by rw [Matrix.transpose_add, Matrix.add_mul, smul_add]; abel
  map_smul' c u := by
    rw [Matrix.transpose_smul, Matrix.smul_mul, RingHom.id_apply, smul_add, smul_comm σ c u]

theorem jordanWlin_apply (σ : F) (u : Matrix (Fin 2) (Fin 2) F) :
    K.jordanWlin σ u = uᵀ * K.H + σ • u := rfl

/-- The pencil `B(w) = D + w + (w² + w)/(σ² + σ) W`. -/
def jordanB (σ w : F) : Matrix (Fin 2) (Fin 2) F →ₗ[F] Matrix (Fin 2) (Fin 2) F :=
  K.D + w • LinearMap.id + ((w ^ 2 + w) * (σ ^ 2 + σ)⁻¹) • K.jordanWlin σ

theorem jordanB_apply (σ w : F) (u : Matrix (Fin 2) (Fin 2) F) :
    K.jordanB σ w u = K.D u + w • u + ((w ^ 2 + w) * (σ ^ 2 + σ)⁻¹) • K.jordanWlin σ u := rfl

/-- Each node lies in the kernel of the pencil at its parameter. -/
theorem jordanB_node [CharP F 2] (hG : K.G = 1) (σ : F) (hH : K.H = !![σ, σ; 0, σ])
    (hs : σ ^ 2 + σ ≠ 0) (t : Fin 10) :
    K.jordanB σ (K.r' t + σ * K.r t) (K.N.u t) = 0 := by
  have hc : ((K.r' t + σ * K.r t) ^ 2 + (K.r' t + σ * K.r t)) * (σ ^ 2 + σ)⁻¹ = K.r t := by
    rw [K.jordan_z_sq hG σ hH t, mul_comm, ← mul_assoc, inv_mul_cancel₀ hs, one_mul]
  rw [jordanB_apply, hc, K.eigen_W hG σ t, jordanWlin_apply]
  ext i j; simp; char2_ring

/-- The pencil at `z₀` on a node of parameter `z`. -/
theorem jordanB_shift [CharP F 2] (hG : K.G = 1) (σ : F) (hH : K.H = !![σ, σ; 0, σ])
    (hs : σ ^ 2 + σ ≠ 0) (z0 : F) (t : Fin 10) :
    K.jordanB σ z0 (K.N.u t) = (z0 + (K.r' t + σ * K.r t)) • (K.N.u t +
      ((z0 + (K.r' t + σ * K.r t) + 1) * (σ ^ 2 + σ)⁻¹) • K.jordanWlin σ (K.N.u t)) := by
  have h1 := K.jordanB_node hG σ hH hs t
  rw [jordanB_apply] at h1 ⊢
  ext i j
  have := congrFun (congrFun h1 i) j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at this ⊢
  linear_combination (norm := char2_ring) this

/-- `1 + κ W` is injective for the Jordan twist. -/
theorem jordan_inj [CharP F 2] (σ : F) (hH : K.H = !![σ, σ; 0, σ]) (κ : F)
    (y : Matrix (Fin 2) (Fin 2) F) (h : y + κ • K.jordanWlin σ y = 0) : y = 0 := by
  rw [jordanWlin_apply, hH, jordan_W] at h
  have e00 := congrFun (congrFun h 0) 0
  have e01 := congrFun (congrFun h 0) 1
  have e10 := congrFun (congrFun h 1) 0
  have e11 := congrFun (congrFun h 1) 1
  simp at e00 e01 e10 e11
  have a : y 0 1 + y 1 0 = 0 := by
    linear_combination (norm := char2_ring) e01 + e10 + κ * σ * e00
  have b10 : y 1 0 = 0 := by linear_combination (norm := char2_ring) e10 + κ * σ * a
  have b01 : y 0 1 = 0 := by linear_combination (norm := char2_ring) a + b10
  have b11 : y 1 1 = 0 := by linear_combination (norm := char2_ring) e11 + κ * σ * b01
  ext i j; fin_cases i <;> fin_cases j <;> simp [e00, b01, b10, b11]

/-- If three nodes on a hyperplane `ℓ = (B(z₀) ·)₀₀` share the parameter `z₀`, any other
parameter carries at most one node. -/
theorem jordan_class [CharP F 2] [IsAlgClosed F] (hG : K.G = 1) (σ : F)
    (hH : K.H = !![σ, σ; 0, σ]) (hs : σ ^ 2 + σ ≠ 0) (z0 : F)
    (ℓ : Matrix (Fin 2) (Fin 2) F →ₗ[F] F) (hℓ3 : finrank F (LinearMap.ker ℓ) ≤ 3)
    (hℓ : ∀ x, ℓ x = K.jordanB σ z0 x 0 0) (v : Matrix (Fin 2) (Fin 2) F) (hv : ℓ v = 1)
    (S : Finset (Fin 10)) (hS : 3 ≤ S.card) (hSz : ∀ t ∈ S, K.r' t + σ * K.r t = z0)
    (z1 : F) (hz1 : z1 ≠ z0) {s s' : Fin 10} (hz : K.r' s + σ * K.r s = z1)
    (hz' : K.r' s' + σ * K.r s' = z1) : s = s' := by
  have hB0 : ∀ t ∈ S, K.jordanB σ z0 (K.N.u t) = 0 := by
    intro t ht; rw [← hSz t ht]; exact K.jordanB_node hG σ hH hs t
  have hℓS : ∀ t ∈ S, ℓ (K.N.u t) = 0 := by
    intro t ht; rw [hℓ, hB0 t ht]; rfl
  have hfac : ∀ x, K.jordanB σ z0 x = ℓ x • K.jordanB σ z0 v := by
    intro x
    have := K.N.vanish_on_ker ℓ hℓ3 (K.jordanB σ z0) S hS hℓS hB0 (x - ℓ x • v)
      (by simp [hv])
    rw [map_sub, map_smul, sub_eq_zero] at this; exact this
  set κ := (z0 + z1 + 1) * (σ ^ 2 + σ)⁻¹
  have hsh : ∀ t, K.r' t + σ * K.r t = z1 →
      K.jordanB σ z0 (K.N.u t) = (z0 + z1) • (K.N.u t + κ • K.jordanWlin σ (K.N.u t)) := by
    intro t ht; rw [K.jordanB_shift hG σ hH hs z0 t, ht]
  have hz01 : z0 + z1 ≠ 0 := by
    intro h; apply hz1; linear_combination (norm := char2_ring) h
  set a := ℓ (K.N.u s')
  set b := ℓ (K.N.u s)
  have key : (z0 + z1) • ((a • K.N.u s + b • K.N.u s') +
      κ • K.jordanWlin σ (a • K.N.u s + b • K.N.u s')) = 0 := by
    calc _ = a • ((z0 + z1) • (K.N.u s + κ • K.jordanWlin σ (K.N.u s))) +
          b • ((z0 + z1) • (K.N.u s' + κ • K.jordanWlin σ (K.N.u s'))) := by
          simp only [map_add, map_smul]; module
      _ = a • (b • K.jordanB σ z0 v) + b • (a • K.jordanB σ z0 v) := by
          rw [← hsh s hz, ← hsh s' hz', hfac (K.N.u s), hfac (K.N.u s')]
      _ = 0 := by
          rw [smul_smul, smul_smul, mul_comm b a, ← add_smul, CharTwo.add_self_eq_zero,
            zero_smul]
  have hy := K.jordan_inj σ hH κ _ ((smul_eq_zero.mp key).resolve_left hz01)
  by_contra hss
  have hind := K.N.indep {s, s'} (by rw [card_pair hss]; norm_num)
    (fun t => if t = s then a else b) (by
      rw [sum_pair hss]; simp only [ite_true, Ne.symm hss, ite_false]; exact hy)
  have ha : a = 0 := by simpa using hind s (by simp)
  have hb : b = 0 := by simpa [Ne.symm hss] using hind s' (by simp)
  have h0 : (z0 + z1) • (K.N.u s + κ • K.jordanWlin σ (K.N.u s)) = 0 := by
    rw [← hsh s hz, hfac, show ℓ (K.N.u s) = b from rfl, hb, zero_smul]
  exact K.N.u_ne s (K.jordan_inj σ hH κ _ ((smul_eq_zero.mp h0).resolve_left hz01))

end SmoothPairCore

end OctonionRank
