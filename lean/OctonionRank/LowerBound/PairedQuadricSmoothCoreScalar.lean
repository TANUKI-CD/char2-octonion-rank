import OctonionRank.LowerBound.PairedQuadricSmoothCoreNormal

/-! Basic consequences of the core data, and the exclusion of the scalar twist. -/

namespace OctonionRank

open Module Matrix

variable {F : Type*} [Field F]

/-- An entry of a `2 × 2` matrix as a linear form. -/
def entry2 (i j : Fin 2) : Matrix (Fin 2) (Fin 2) F →ₗ[F] F where
  toFun M := M i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem e2_apply (i j a b : Fin 2) :
    (e2 i j : Matrix (Fin 2) (Fin 2) F) a b = if a = i ∧ b = j then 1 else 0 := rfl

@[simp] theorem entry2_apply (i j : Fin 2) (M : Matrix (Fin 2) (Fin 2) F) : entry2 i j M = M i j :=
  rfl

namespace SmoothNodes

variable (N : SmoothNodes F)

/-- A quadratic relation between linear forms holding at the nodes holds at every
rank-one matrix. -/
theorem quad_zero_rank_one [CharP F 2] [IsAlgClosed F]
    (a b c d : Matrix (Fin 2) (Fin 2) F →ₗ[F] F) (h : ∀ t, a (N.u t) * b (N.u t) = c (N.u t) * d (N.u t))
    (u : Matrix (Fin 2) (Fin 2) F) (hu : u.det = 0) : a u * b u = c u * d u := by
  let Bq : Matrix (Fin 2) (Fin 2) F →ₗ[F] Matrix (Fin 2) (Fin 2) F →ₗ[F] F :=
    LinearMap.mk₂ F (fun u v => a u * b v - c u * d v)
      (fun _ _ _ => by simp [add_mul]; ring) (fun _ _ _ => by simp; ring)
      (fun _ _ _ => by simp [mul_add]; ring) (fun _ _ _ => by simp; ring)
  obtain ⟨ρ, hρ⟩ := N.unique22_nodes Bq (fun t => by
    simp only [Bq, LinearMap.mk₂_apply]; rw [h t]; ring)
  have := hρ u
  simp only [Bq, LinearMap.mk₂_apply, hu, mul_zero] at this
  exact sub_eq_zero.mp this

end SmoothNodes

namespace SmoothPairCore

variable (K : SmoothPairCore F)

theorem eigen' (hG : K.G = 1) (t : Fin 10) :
    K.D (K.N.u t) = K.r' t • K.N.u t + K.r t • ((K.N.u t)ᵀ * K.H) := by
  rw [K.eigen t, hG, Matrix.one_mul]

/-- The spread lemma: the image of `W = T + σ` lies in the span of the nodes whose parameter
`z = r' + σ r` differs from any given value. -/
theorem spread_W [CharP F 2] (hG : K.G = 1) (σ z0 : F) (X : Matrix (Fin 2) (Fin 2) F) :
    ∃ c : Fin 10 → F, Xᵀ * K.H + σ • X =
      ∑ t, (c t * (K.r' t + σ * K.r t + z0)) • K.N.u t := by
  obtain ⟨c, h1, h2⟩ := K.spread X
  refine ⟨c, ?_⟩
  have hT : ∀ t, K.r t • ((K.N.u t)ᵀ * K.H) = K.D (K.N.u t) + K.r' t • K.N.u t := by
    intro t; rw [K.eigen' hG t]
    rw [add_comm, ← add_assoc, ← add_smul, CharTwo.add_self_eq_zero, zero_smul, zero_add]
  have e1 : Xᵀ * K.H = ∑ t, (c t * K.r' t) • K.N.u t := by
    have hc : ∀ t, ((c t * K.r t) • K.N.u t)ᵀ * K.H =
        K.D (c t • K.N.u t) + (c t * K.r' t) • K.N.u t := by
      intro t
      rw [Matrix.transpose_smul, Matrix.smul_mul, mul_smul, hT, map_smul, smul_add, smul_smul]
    calc Xᵀ * K.H = ∑ t, ((c t * K.r t) • K.N.u t)ᵀ * K.H := by
          rw [← h2, Matrix.transpose_sum, Matrix.sum_mul]
      _ = K.D (∑ t, c t • K.N.u t) + ∑ t, (c t * K.r' t) • K.N.u t := by
          rw [map_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun t _ => hc t
      _ = _ := by rw [h1, map_zero, zero_add]
  rw [e1, ← h2, Finset.smul_sum]
  have : ∑ t, (c t * (K.r' t + σ * K.r t + z0)) • K.N.u t =
      ∑ t, (c t * K.r' t) • K.N.u t + ∑ t, σ • ((c t * K.r t) • K.N.u t) +
        z0 • ∑ t, c t • K.N.u t := by
    rw [Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro t _
    simp only [smul_smul, ← add_smul]; congr 1; ring
  rw [this, h1, smul_zero, add_zero]

/-- If all nodes share the parameter `z0`, the twist plus `σ` vanishes. -/
theorem W_zero_of_const [CharP F 2] (hG : K.G = 1) (σ z0 : F)
    (hz : ∀ t, K.r' t + σ * K.r t + z0 = 0) (X : Matrix (Fin 2) (Fin 2) F) :
    Xᵀ * K.H + σ • X = 0 := by
  obtain ⟨c, hc⟩ := K.spread_W hG σ z0 X
  rw [hc]; simp [hz]

/-- The scalar twist is impossible. -/
theorem false_of_scalar [CharP F 2] [IsAlgClosed F] (hG : K.G = 1) (δ : F)
    (hH : K.H = δ • 1) : False := by
  have hδ : δ ≠ 0 := by
    intro h0; have := K.hH; rw [hH, h0, zero_smul] at this
    exact not_isUnit_zero this
  have hev : ∀ t, K.D (K.N.u t) = K.r' t • K.N.u t + (K.r t * δ) • (K.N.u t)ᵀ := by
    intro t; rw [K.eigen' hG, hH, Matrix.mul_smul, Matrix.mul_one, smul_smul]
  set z : Fin 10 → F := fun t => K.r' t + δ * K.r t with hz
  -- the three forms killing the alternating matrices
  let f : Fin 3 → Matrix (Fin 2) (Fin 2) F →ₗ[F] F := ![entry2 0 0, entry2 1 1,
    entry2 0 1 + entry2 1 0]
  have hfT : ∀ a (M : Matrix (Fin 2) (Fin 2) F), f a Mᵀ = f a M := by
    intro a M; fin_cases a <;> simp [f, add_comm]
  have hnode : ∀ a t, f a (K.D (K.N.u t)) = z t * f a (K.N.u t) := by
    intro a t
    rw [hev, map_add, map_smul, map_smul, hfT, smul_eq_mul, smul_eq_mul, hz]; ring
  have hpair : ∀ a b u, u.det = 0 → f a (K.D u) * f b u = f b (K.D u) * f a u := by
    intro a b
    exact K.N.quad_zero_rank_one ((f a).comp K.D) (f b) ((f b).comp K.D) (f a) (fun t => by
      simp only [LinearMap.comp_apply]; rw [hnode, hnode]; ring)
  have hdet : ∀ i j : Fin 2, (e2 i j : Matrix (Fin 2) (Fin 2) F).det = 0 := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [e2, Matrix.det_fin_two]
  set a0 := K.D (e2 0 0) 0 0 with ha0
  have P (a b : Fin 3) (u : Matrix (Fin 2) (Fin 2) F) (hu : u.det = 0) := hpair a b u hu
  have d2 (i j k l : Fin 2) : (e2 i j + e2 k l : Matrix (Fin 2) (Fin 2) F).det = 0 ∨ True :=
    Or.inr trivial
  have g1 : K.D (e2 0 0) 1 1 = 0 := by
    have := P 0 1 _ (hdet 0 0); simp [f, e2] at this; first | exact this.symm | exact this | linear_combination this | linear_combination -this
  have g2 : K.D (e2 0 0) 0 1 + K.D (e2 0 0) 1 0 = 0 := by
    have := P 0 2 _ (hdet 0 0); simp [f, e2] at this; first | exact this.symm | exact this | linear_combination this | linear_combination -this
  have g3 : K.D (e2 1 1) 0 0 = 0 := by
    have := P 1 0 _ (hdet 1 1); simp [f, e2] at this; first | exact this.symm | exact this | linear_combination this | linear_combination -this
  have g4 : K.D (e2 1 1) 0 1 + K.D (e2 1 1) 1 0 = 0 := by
    have := P 1 2 _ (hdet 1 1); simp [f, e2] at this; first | exact this.symm | exact this | linear_combination this | linear_combination -this
  have g5 : K.D (e2 0 1) 0 0 = 0 := by
    have := P 2 0 _ (hdet 0 1); simp [f, e2] at this; first | exact this.symm | exact this | linear_combination this | linear_combination -this
  have g6 : K.D (e2 0 1) 1 1 = 0 := by
    have := P 2 1 _ (hdet 0 1); simp [f, e2] at this; first | exact this.symm | exact this | linear_combination this | linear_combination -this
  have g7 : K.D (e2 1 0) 0 0 = 0 := by
    have := P 2 0 _ (hdet 1 0); simp [f, e2] at this; first | exact this.symm | exact this | linear_combination this | linear_combination -this
  have g8 : K.D (e2 1 0) 1 1 = 0 := by
    have := P 2 1 _ (hdet 1 0); simp [f, e2] at this; first | exact this.symm | exact this | linear_combination this | linear_combination -this
  have g9 : K.D (e2 0 1) 0 1 + K.D (e2 0 1) 1 0 = a0 := by
    have := P 0 2 (e2 0 0 + e2 0 1) (by simp [e2, Matrix.det_fin_two])
    rw [map_add] at this; simp [f, e2_apply] at this
    linear_combination (norm := char2_ring) this - g2 + g5 + ha0
  have g10 : K.D (e2 1 0) 0 1 + K.D (e2 1 0) 1 0 = a0 := by
    have := P 0 2 (e2 0 0 + e2 1 0) (by simp [e2, Matrix.det_fin_two])
    rw [map_add] at this; simp [f, e2_apply] at this
    linear_combination (norm := char2_ring) this - g2 + g7 + ha0
  have g11 : K.D (e2 1 1) 1 1 = a0 := by
    have := P 1 2 (e2 1 1 + e2 0 1) (by simp [e2, Matrix.det_fin_two])
    rw [map_add] at this; simp [f, e2_apply] at this
    linear_combination (norm := char2_ring) this - g4 + g6 + g9
  have hlin : ∀ a (u : Matrix (Fin 2) (Fin 2) F), f a (K.D u) = a0 * f a u := by
    intro a u
    rw [lin_mat2 K.D u]
    fin_cases a <;> simp [f]
    · linear_combination u 0 1 * g5 + u 1 0 * g7 + u 1 1 * g3
    · linear_combination u 0 0 * g1 + u 0 1 * g6 + u 1 0 * g8 + u 1 1 * g11
    · linear_combination u 0 0 * g2 + u 0 1 * g9 + u 1 0 * g10 + u 1 1 * g4
  have hzc : ∀ t, K.r' t + δ * K.r t + a0 = 0 := by
    intro t
    have e : ∀ a, (z t - a0) * f a (K.N.u t) = 0 := by
      intro a; rw [sub_mul, ← hnode, hlin, sub_self]
    by_contra hne
    have hne' : z t - a0 ≠ 0 := by
      intro h0; apply hne; rw [sub_eq_zero] at h0
      simp only [hz] at h0; rw [h0, CharTwo.add_self_eq_zero]
    have z0 := (mul_eq_zero.mp (e 0)).resolve_left hne'
    have z1 := (mul_eq_zero.mp (e 1)).resolve_left hne'
    have z2 := (mul_eq_zero.mp (e 2)).resolve_left hne'
    simp [f] at z0 z1 z2
    have hd := K.N.det_zero t
    rw [Matrix.det_fin_two, z0, z1] at hd
    have h10 : K.N.u t 1 0 = K.N.u t 0 1 := by linear_combination (norm := char2_ring) z2
    rw [h10] at hd
    have h01 : K.N.u t 0 1 = 0 := by
      have : K.N.u t 0 1 ^ 2 = 0 := by linear_combination -hd
      exact pow_eq_zero_iff (by norm_num) |>.mp this
    apply K.N.u_ne t
    ext i j; fin_cases i <;> fin_cases j <;> simp [z0, z1, h01, h10]
  have hW := K.W_zero_of_const hG δ a0 hzc (e2 0 1)
  have := (congrFun (congrFun hW 0) 1).symm
  rw [hH] at this
  simp [e2, Matrix.mul_apply, Fin.sum_univ_two] at this
  exact hδ this.symm

end SmoothPairCore

end OctonionRank
