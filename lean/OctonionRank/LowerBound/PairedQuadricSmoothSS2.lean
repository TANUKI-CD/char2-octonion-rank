import OctonionRank.LowerBound.PairedQuadricSmoothSS1
import OctonionRank.LowerBound.PolyMatMult

/-! The semisimple nonunit case: the quadratic matrix pencil `(σ²+σ)(D+z) + (z²+z) W` is
block triangular. If the determinant of its mixed block is not identically zero, the ten nodes
would be in the kernels of a pencil with nonzero determinant of degree at most six. Hence the
mixed block of `D` satisfies `d₁₁ + d₂₂ = 1`, `t d₁₂ + t' d₂₁ = σ²`, `d₁₁ d₂₂ = d₁₂ d₂₁`. -/

namespace OctonionRank

open Module Matrix Polynomial

variable {F : Type*} [Field F]

/-- Flattening of `2 × 2` matrices, pure coordinates first. -/
def flat2 : Matrix (Fin 2) (Fin 2) F →ₗ[F] (Fin 4 → F) where
  toFun u := ![u 0 0, u 1 1, u 0 1, u 1 0]
  map_add' u v := by funext i; fin_cases i <;> simp
  map_smul' c u := by funext i; fin_cases i <;> simp

theorem flat2_injective : Function.Injective (flat2 : Matrix (Fin 2) (Fin 2) F →ₗ[F] _) := by
  intro u v h
  have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
  have h3 := congrFun h 3
  simp [flat2] at h0 h1 h2 h3
  ext i j; fin_cases i <;> fin_cases j <;> assumption

namespace SmoothNodes

variable (N : SmoothNodes F)

theorem indep_flat2 (S : Finset (Fin 10)) (hS : S.card ≤ 4) :
    LinearIndependent F (fun t : S => flat2 (N.u t)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  let c : Fin 10 → F := fun t => if h : t ∈ S then g ⟨t, h⟩ else 0
  have hsum : ∑ t ∈ S, c t • N.u t = 0 := by
    apply flat2_injective
    rw [map_sum, map_zero, ← hg, ← Finset.sum_attach S]
    apply Finset.sum_congr rfl
    intro t _
    simp [c, t.2]
  have := N.indep S hS c hsum i i.2
  simpa [c] using this

end SmoothNodes

theorem natDegree_quad_le (a b c : F) : (C a * X ^ 2 + C b * X + C c).natDegree ≤ 2 := by
  compute_degree

namespace SmoothPairCore

variable (K : SmoothPairCore F)

/-- Entries of `D u` in terms of the images of the matrix units. -/
theorem D_apply_entries (u : Matrix (Fin 2) (Fin 2) F) (i j : Fin 2) :
    K.D u i j = u 0 0 * K.D (e2 0 0) i j + u 0 1 * K.D (e2 0 1) i j +
      u 1 0 * K.D (e2 1 0) i j + u 1 1 * K.D (e2 1 1) i j := by
  rw [lin_mat2 K.D u]; simp

/-- `z = r' + σ r` satisfies `z² + z = (σ² + σ) r` when `det H = σ²`. -/
theorem z_sq [CharP F 2] (hG : K.G = 1) (σ : F) (hσ : K.H.det = σ ^ 2) (t : Fin 10) :
    (K.r' t + σ * K.r t) ^ 2 + (K.r' t + σ * K.r t) = (σ ^ 2 + σ) * K.r t := by
  have h := K.rk2 t
  rw [hG, Matrix.det_one, one_mul, hσ] at h
  linear_combination (norm := char2_ring) h

/-- The determinant relations of the mixed block (semisimple nonunit case). -/
theorem ss_det_relations [CharP F 2] [IsAlgClosed F] (hG : K.G = 1) (t t' σ : F)
    (hH : K.H = !![t, 0; 0, t']) (hσ : σ ^ 2 = t * t') (hσ0 : σ ≠ 0) (hσ1 : σ ≠ 1)
    (ht : t ≠ 0) (htt : t ≠ t') :
    K.D (e2 0 1) 0 1 + K.D (e2 1 0) 1 0 = 1 ∧
      t * K.D (e2 1 0) 0 1 + t' * K.D (e2 0 1) 1 0 = σ ^ 2 ∧
      K.D (e2 0 1) 0 1 * K.D (e2 1 0) 1 0 = K.D (e2 1 0) 0 1 * K.D (e2 0 1) 1 0 := by
  classical
  obtain ⟨a01, a10, b01, b10⟩ := K.ss_mixed_rows hG t t' σ hH hσ hσ0 hσ1 ht
  have hQ0 : σ ^ 2 + σ ≠ 0 := by
    intro h0
    have : σ * (σ + 1) = 0 := by linear_combination h0
    rcases mul_eq_zero.mp this with h | h
    · exact hσ0 h
    · exact hσ1 (by linear_combination (norm := char2_ring) h)
  have hs1 : σ + 1 ≠ 0 := fun h => hσ1 (by linear_combination (norm := char2_ring) h)
  have hτ : t + σ ≠ 0 := by
    intro h0
    have e : σ = t := by linear_combination (norm := char2_ring) h0
    apply htt
    have : t * (t - t') = 0 := by rw [← e] at hσ ⊢; linear_combination (norm := char2_ring) hσ
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left ht)
  have hτ' : t' + σ ≠ 0 := by
    intro h0
    have e : σ = t' := by linear_combination (norm := char2_ring) h0
    apply htt
    have ht' : t' ≠ 0 := by rintro rfl; apply hσ0; simpa [e] using e
    have : t' * (t - t') = 0 := by rw [← e] at hσ ⊢; linear_combination (norm := char2_ring) hσ
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left ht')
  have hdetH : K.H.det = σ ^ 2 := by rw [hH, Matrix.det_fin_two_of, hσ]; ring
  set d11 := K.D (e2 0 1) 0 1
  set d12 := K.D (e2 1 0) 0 1
  set d21 := K.D (e2 0 1) 1 0
  set d22 := K.D (e2 1 0) 1 0
  set c2 := σ ^ 2 + σ ^ 4 + (σ ^ 2 + σ) * (t * d12 + t' * d21) + σ ^ 2 * (σ + 1) * (d11 + d22) with hc2
  set c1 := (σ ^ 2 + σ) * (t * d12 + t' * d21 + σ ^ 2 * (d11 + d22)) with hc1
  set c0 := (σ ^ 2 + σ) ^ 2 * (d11 * d22 + d12 * d21) with hc0
  suffices hc : c0 = 0 ∧ c1 = 0 ∧ c2 = 0 by
    obtain ⟨e0, e1, e2'⟩ := hc
    rw [hc0] at e0; rw [hc1] at e1; rw [hc2] at e2'
    have f1 : t * d12 + t' * d21 + σ ^ 2 * (d11 + d22) = 0 :=
      (mul_eq_zero.mp e1).resolve_left hQ0
    have f2 : (σ ^ 2 * (σ + 1) ^ 2) * (1 + d11 + d22) = 0 := by
      linear_combination (norm := char2_ring) e2' + (σ ^ 2 + σ) * f1
    have f3 : 1 + d11 + d22 = 0 := (mul_eq_zero.mp f2).resolve_left
      (mul_ne_zero (pow_ne_zero 2 hσ0) (pow_ne_zero 2 hs1))
    have f4 : d11 * d22 + d12 * d21 = 0 := (mul_eq_zero.mp e0).resolve_left (pow_ne_zero 2 hQ0)
    refine ⟨by linear_combination (norm := char2_ring) f3, ?_, by
      linear_combination (norm := char2_ring) f4⟩
    linear_combination (norm := char2_ring) f1 + σ ^ 2 * f3
  by_contra hne
  let p00 : F[X] := C (t + σ) * X ^ 2 + C ((σ ^ 2 + σ) + t + σ) * X + C ((σ ^ 2 + σ) * K.D (e2 0 0) 0 0)
  let p01 : F[X] := C ((σ ^ 2 + σ) * K.D (e2 1 1) 0 0)
  let x00 : F[X] := C ((σ ^ 2 + σ) * K.D (e2 0 1) 0 0)
  let x01 : F[X] := C ((σ ^ 2 + σ) * K.D (e2 1 0) 0 0)
  let p10 : F[X] := C ((σ ^ 2 + σ) * K.D (e2 0 0) 1 1)
  let p11 : F[X] := C (t' + σ) * X ^ 2 + C ((σ ^ 2 + σ) + t' + σ) * X + C ((σ ^ 2 + σ) * K.D (e2 1 1) 1 1)
  let x10 : F[X] := C ((σ ^ 2 + σ) * K.D (e2 0 1) 1 1)
  let x11 : F[X] := C ((σ ^ 2 + σ) * K.D (e2 1 0) 1 1)
  let m00 : F[X] := C σ * X ^ 2 + C ((σ ^ 2 + σ) + σ) * X + C ((σ ^ 2 + σ) * d11)
  let m01 : F[X] := C t' * X ^ 2 + C t' * X + C ((σ ^ 2 + σ) * d12)
  let m10 : F[X] := C t * X ^ 2 + C t * X + C ((σ ^ 2 + σ) * d21)
  let m11 : F[X] := C σ * X ^ 2 + C ((σ ^ 2 + σ) + σ) * X + C ((σ ^ 2 + σ) * d22)
  let Bt : Matrix (Fin 4) (Fin 4) F[X] :=
    !![p00, p01, x00, x01; p10, p11, x10, x11; 0, 0, m00, m01; 0, 0, m10, m11]
  have heval : ∀ (w : F) (u : Matrix (Fin 2) (Fin 2) F),
      (Bt.map (Polynomial.eval w)).mulVec (flat2 u) =
        flat2 ((σ ^ 2 + σ) • (K.D u + w • u) + (w ^ 2 + w) • (uᵀ * K.H + σ • u)) := by
    intro w u
    have hDu := K.D_apply_entries u
    funext i
    rw [hH]
    fin_cases i <;>
      simp [Bt, flat2, Matrix.mulVec, dotProduct, Fin.sum_univ_four, p00, p01, x00, x01, p10,
        p11, x10, x11, m00, m01, m10, m11, Matrix.mul_apply, Fin.sum_univ_two, hDu, a01, a10,
        b01, b10, d11, d12, d21, d22] <;> ring
  have hk : ∀ s, (Bt.map (Polynomial.eval (K.r' s + σ * K.r s))).mulVec (flat2 (K.N.u s)) = 0 := by
    intro s
    rw [heval]
    have e := K.eigen_W hG σ s
    have hz := K.z_sq hG σ hdetH s
    have : (σ ^ 2 + σ) • (K.D (K.N.u s) + (K.r' s + σ * K.r s) • K.N.u s) +
        ((K.r' s + σ * K.r s) ^ 2 + (K.r' s + σ * K.r s)) •
          ((K.N.u s)ᵀ * K.H + σ • K.N.u s) = 0 := by
      rw [e, hz]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
      char2_ring
    rw [this, map_zero]
  have hnz : ∀ w, Bt.map (Polynomial.eval w) ≠ 0 := by
    intro w h0
    have hall : ∀ u : Matrix (Fin 2) (Fin 2) F,
        (σ ^ 2 + σ) • (K.D u + w • u) + (w ^ 2 + w) • (uᵀ * K.H + σ • u) = 0 := by
      intro u
      apply flat2_injective
      rw [← heval, h0, Matrix.zero_mulVec, map_zero]
    have hmix : ∀ s, K.r' s + σ * K.r s + w ≠ 0 → K.N.u s 0 1 = 0 ∧ K.N.u s 1 0 = 0 := by
      intro s hs
      have e := K.eigen_W hG σ s
      have hz := K.z_sq hG σ hdetH s
      have h1 := hall (K.N.u s)
      rw [e] at h1
      have g01 := congrFun (congrFun h1 0) 1
      have g10 := congrFun (congrFun h1 1) 0
      rw [hH] at g01 g10
      simp [Matrix.mul_apply, Fin.sum_univ_two] at g01 g10
      set z := K.r' s + σ * K.r s
      have k01 : (z + w) * ((σ ^ 2 + σ) * K.N.u s 0 1 + (w + z + 1) * (t' * K.N.u s 1 0 + σ * K.N.u s 0 1)) = 0 := by
        linear_combination (norm := char2_ring) g01 + (t' * K.N.u s 1 0 + σ * K.N.u s 0 1) * hz
      have k10 : (z + w) * ((σ ^ 2 + σ) * K.N.u s 1 0 + (w + z + 1) * (t * K.N.u s 0 1 + σ * K.N.u s 1 0)) = 0 := by
        linear_combination (norm := char2_ring) g10 + (t * K.N.u s 0 1 + σ * K.N.u s 1 0) * hz
      have hzw : z + w ≠ 0 := hs
      have l01 := (mul_eq_zero.mp k01).resolve_left hzw
      have l10 := (mul_eq_zero.mp k10).resolve_left hzw
      have m01' : (σ ^ 2 + σ) ^ 2 * K.N.u s 0 1 = 0 := by
        linear_combination (norm := char2_ring) ((σ ^ 2 + σ) + (w + z + 1) * σ) * l01 + (w + z + 1) * t' * l10 +
          (w + z + 1) ^ 2 * K.N.u s 0 1 * hσ
      have m10' : (σ ^ 2 + σ) ^ 2 * K.N.u s 1 0 = 0 := by
        linear_combination (norm := char2_ring) ((σ ^ 2 + σ) + (w + z + 1) * σ) * l10 + (w + z + 1) * t * l01 +
          (w + z + 1) ^ 2 * K.N.u s 1 0 * hσ
      exact ⟨(mul_eq_zero.mp m01').resolve_left (pow_ne_zero 2 hQ0),
        (mul_eq_zero.mp m10').resolve_left (pow_ne_zero 2 hQ0)⟩
    obtain ⟨c, hc⟩ := K.spread_W hG σ w (e2 0 1)
    have h01 := congrFun (congrFun hc 0) 1
    rw [hH] at h01
    simp [e2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sum_apply] at h01
    apply hσ0
    rw [h01]
    apply Finset.sum_eq_zero
    intro s _
    by_cases hs : K.r' s + σ * K.r s + w = 0
    · simp [hs]
    · simp [(hmix s hs).1]
  -- the determinant
  have hdetB : Bt.det = (p00 * p11 - p01 * p10) * (m00 * m11 - m01 * m10) := by
    rw [det_four_explicit]; simp [Bt]; ring
  have hσC : C σ ^ 2 = C t * C t' := by rw [← C_pow, ← C_mul, hσ]
  have hM : m00 * m11 - m01 * m10 = C c0 + C c1 * X + C c2 * X ^ 2 := by
    simp only [m00, m01, m10, m11, hc0, hc1, hc2, C_add, C_mul, C_pow, C_1]
    linear_combination (norm := char2_ring) (X ^ 4 + X ^ 2) * hσC
  have hMne : C c0 + C c1 * X + C c2 * X ^ 2 ≠ 0 := by
    intro h0
    apply hne
    have e0 := congrArg (fun p => coeff p 0) h0
    have e1 := congrArg (fun p => coeff p 1) h0
    have e2 := congrArg (fun p => coeff p 2) h0
    simp [coeff_X, coeff_X_pow] at e0 e1 e2
    exact ⟨e0, e1, e2⟩
  have hP4 : (p00 * p11 - p01 * p10).natDegree = 4 := by
    have h1 : p00.natDegree = 2 := natDegree_quadratic hτ
    have h2 : p11.natDegree = 2 := natDegree_quadratic hτ'
    have hp00 : p00 ≠ 0 := by intro h; rw [h] at h1; simp at h1
    have hp11 : p11 ≠ 0 := by intro h; rw [h] at h2; simp at h2
    have h3 : (p00 * p11).natDegree = 4 := by rw [natDegree_mul hp00 hp11, h1, h2]
    have h4 : (p01 * p10).natDegree = 0 := by
      show (C _ * C _ : F[X]).natDegree = 0
      rw [← C_mul]; exact natDegree_C _
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [h3, h4]; norm_num), h3]
  have hPne : p00 * p11 - p01 * p10 ≠ 0 := by
    intro h; rw [h] at hP4; simp at hP4
  have hBne : Bt.det ≠ 0 := by
    rw [hdetB, hM]; exact mul_ne_zero hPne hMne
  have hdeg : Bt.det.natDegree ≤ 6 := by
    rw [hdetB, hM]
    refine natDegree_mul_le.trans ?_
    have : (C c0 + C c1 * X + C c2 * X ^ 2).natDegree ≤ 2 := by compute_degree
    omega
  have := card_le_natDegree_det Bt hBne (fun s => flat2 (K.N.u s))
    (fun s => K.r' s + σ * K.r s) hk (K.N.indep_flat2) hnz
  omega

end SmoothPairCore

end OctonionRank
