import OctonionRank.LowerBound.PairedQuadricSmoothCoreScalar

/-! Basic tools for the core contradiction: distinct nodes have distinct kernels, a product of
two linear forms vanishing on rank-one matrices has a zero factor, and the quadratic identity
`Θ = 0` on rank-one matrices obtained from a left kernel vector of `W = T + σ`. -/

namespace OctonionRank

open Module Matrix

variable {F : Type*} [Field F]

namespace SmoothNodes

variable (N : SmoothNodes F)

/-- Two nodes killed by the same nonzero row vector coincide. -/
theorem left_ker_unique [CharP F 2] [IsAlgClosed F] {s t : Fin 10} (v : Fin 2 → F) (hv : v ≠ 0)
    (hs : Matrix.vecMul v (N.u s) = 0) (ht : Matrix.vecMul v (N.u t) = 0) : s = t := by
  obtain ⟨A, B, hA, hB, hc⟩ := N.exists_chart
  set N' := N.transform A B hA hB with hN'
  have hdA := (Matrix.isUnit_iff_isUnit_det A).mp hA
  set v' := Matrix.vecMul v A⁻¹ with hv'def
  have hvA : Matrix.vecMul v' A = v := by
    rw [hv'def, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hdA, Matrix.vecMul_one]
  have hv' : v' ≠ 0 := by
    intro h; apply hv; rw [← hvA, h, Matrix.zero_vecMul]
  have key : ∀ r, Matrix.vecMul v (N.u r) = 0 → v' 0 + v' 1 * N'.nx r = 0 := by
    intro r hr
    have h1 : Matrix.vecMul v' (N'.u r) = 0 := by
      show Matrix.vecMul v' (A * N.u r * Bᵀ) = 0
      rw [Matrix.mul_assoc, ← Matrix.vecMul_vecMul, hvA, ← Matrix.vecMul_vecMul, hr,
        Matrix.zero_vecMul]
    rw [N'.u_eq hc r] at h1
    have h0 := congrFun h1 0
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two] at h0
    have h2 : N'.u r 0 0 * (v' 0 + v' 1 * N'.nx r) = 0 := by linear_combination h0
    exact (mul_eq_zero.mp h2).resolve_left (hc.corner r)
  have k1 := key s hs
  have k2 := key t ht
  have hv1 : v' 1 ≠ 0 := by
    intro h1
    apply hv'
    funext i; fin_cases i
    · simpa [h1] using k1
    · simpa using h1
  apply (N'.graph hc).2
  have : v' 1 * (N'.nx s - N'.nx t) = 0 := by linear_combination k1 - k2
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hv1)

/-- Two nodes killed by the same nonzero column vector coincide. -/
theorem right_ker_unique [CharP F 2] [IsAlgClosed F] {s t : Fin 10} (w : Fin 2 → F) (hw : w ≠ 0)
    (hs : (N.u s).mulVec w = 0) (ht : (N.u t).mulVec w = 0) : s = t := by
  apply N.swap.left_ker_unique w hw
  · show Matrix.vecMul w (N.u s)ᵀ = 0; rw [Matrix.vecMul_transpose]; exact hs
  · show Matrix.vecMul w (N.u t)ᵀ = 0; rw [Matrix.vecMul_transpose]; exact ht

end SmoothNodes

/-- If at every vector one of two linear maps vanishes, one of them vanishes identically. -/
theorem or_zero_of_forall {V W₁ W₂ : Type*} [AddCommGroup V] [Module F V] [AddCommGroup W₁]
    [Module F W₁] [AddCommGroup W₂] [Module F W₂] (Φ : V →ₗ[F] W₁) (Ψ : V →ₗ[F] W₂)
    (h : ∀ v, Φ v = 0 ∨ Ψ v = 0) : Φ = 0 ∨ Ψ = 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨hΦ, hΨ⟩ := hc
  obtain ⟨p, hp⟩ : ∃ p, Φ p ≠ 0 := by
    by_contra h0; push Not at h0; exact hΦ (LinearMap.ext h0)
  obtain ⟨q, hq⟩ : ∃ q, Ψ q ≠ 0 := by
    by_contra h0; push Not at h0; exact hΨ (LinearMap.ext h0)
  have hp' : Ψ p = 0 := (h p).resolve_left hp
  have hq' : Φ q = 0 := (h q).resolve_right hq
  rcases h (p + q) with h1 | h1
  · rw [map_add, hq', add_zero] at h1; exact hp h1
  · rw [map_add, hp', zero_add] at h1; exact hq h1

/-- A product of two linear forms vanishing on all rank-one `2 × 2` matrices has a zero
factor. -/
theorem bilin_prod_zero (a b : Matrix (Fin 2) (Fin 2) F →ₗ[F] F)
    (h : ∀ u : Matrix (Fin 2) (Fin 2) F, u.det = 0 → a u * b u = 0) : a = 0 ∨ b = 0 := by
  let Φ : (Matrix (Fin 2) (Fin 2) F →ₗ[F] F) → (Fin 2 → F) →ₗ[F] (Fin 2 → F) →ₗ[F] F :=
    fun c => LinearMap.mk₂ F (fun q p => c (Matrix.vecMulVec p q))
      (fun q q' p => by rw [Matrix.vecMulVec_add, map_add])
      (fun r q p => by rw [Matrix.vecMulVec_smul, map_smul])
      (fun q p p' => by rw [Matrix.add_vecMulVec, map_add])
      (fun q r p => by rw [Matrix.smul_vecMulVec, map_smul])
  have hdet : ∀ p q : Fin 2 → F, (Matrix.vecMulVec p q).det = 0 := by
    intro p q; simp [Matrix.det_fin_two, Matrix.vecMulVec_apply]; ring
  have h1 : ∀ q, Φ a q = 0 ∨ Φ b q = 0 := by
    intro q
    apply or_zero_of_forall
    intro p
    simpa [Φ] using h _ (hdet p q)
  have hz : ∀ c : Matrix (Fin 2) (Fin 2) F →ₗ[F] F, Φ c = 0 → c = 0 := by
    intro c hc
    have e : ∀ i j, c (e2 i j) = 0 := by
      intro i j
      have := LinearMap.congr_fun (LinearMap.congr_fun hc (Pi.single j 1)) (Pi.single i 1)
      simp only [Φ, LinearMap.mk₂_apply, LinearMap.zero_apply] at this
      convert this using 2
      ext a b; fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
        simp [e2, Matrix.vecMulVec_apply]
    ext u
    rw [lin_mat2 c u]; simp [e]
  rcases or_zero_of_forall (Φ a) (Φ b) h1 with h2 | h2
  · exact Or.inl (hz a h2)
  · exact Or.inr (hz b h2)

namespace SmoothPairCore

variable (K : SmoothPairCore F)

/-- The orientation equation with `z = r' + σ r` and `W u = uᵀ H + σ u`. -/
theorem eigen_W [CharP F 2] (hG : K.G = 1) (σ : F) (t : Fin 10) :
    K.D (K.N.u t) = (K.r' t + σ * K.r t) • K.N.u t +
      K.r t • ((K.N.u t)ᵀ * K.H + σ • K.N.u t) := by
  ext i j
  simp only [K.eigen' hG t, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  char2_ring

/-- The quadratic identity `Θ = 0` on rank-one matrices, for a left kernel vector `ν` of
`W = T + σ` lying in the row space of `W`. -/
theorem theta [CharP F 2] [IsAlgClosed F] (hG : K.G = 1) (σ : F) (hσ : σ ^ 2 = K.H.det)
    (ν l : Matrix (Fin 2) (Fin 2) F →ₗ[F] F) (hν : ∀ u, ν (uᵀ * K.H + σ • u) = 0)
    (hl : ∀ u, l (uᵀ * K.H + σ • u) = ν u) (u : Matrix (Fin 2) (Fin 2) F) (hu : u.det = 0) :
    (σ ^ 2 + σ) * (l (K.D u) * ν u + ν (K.D u) * l u) + ν (K.D u) ^ 2 + ν (K.D u) * ν u = 0 := by
  let Bq : Matrix (Fin 2) (Fin 2) F →ₗ[F] Matrix (Fin 2) (Fin 2) F →ₗ[F] F :=
    LinearMap.mk₂ F (fun u v => (σ ^ 2 + σ) * (l (K.D u) * ν v + ν (K.D u) * l v) +
        ν (K.D u) * ν (K.D v) + ν (K.D u) * ν v)
      (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring)
      (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring)
  obtain ⟨ρ, hρ⟩ := K.N.unique22_nodes Bq (fun t => by
    simp only [Bq, LinearMap.mk₂_apply]
    have e := K.eigen_W hG σ t
    have rk := K.rk2 t
    rw [hG, Matrix.det_one, one_mul, ← hσ] at rk
    rw [e]
    simp only [map_add, map_smul, smul_eq_mul, hν, hl, mul_zero, add_zero]
    linear_combination (norm := char2_ring) (ν (K.N.u t)) ^ 2 * rk)
  have := hρ u
  simp only [Bq, LinearMap.mk₂_apply, hu, mul_zero] at this
  linear_combination this

end SmoothPairCore

end OctonionRank
