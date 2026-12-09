import OctonionRank.LowerBound.PairedQuadricCFCurve

/-! The cross relation of a common-factor partner along a quartic curve through ten nodes, in
an abstract form usable for both the smooth and the cone side. Either the projected vectors lie
on a conic, or the cross relation equals the node polynomial times an even quadratic vector
`a + c X²`, which produces the linear relations `(O1)` and `(O2)` at the nodes. -/

namespace OctonionRank

open Module Matrix Polynomial Finset

variable {F : Type*} [Field F]

/-- If the square roots of two parallel coefficient vectors give a vanishing linear relation
`Σ Mₖ (raₖ + X rcₖ) = 0` between independent polynomials, the vectors vanish. -/
theorem exists_cross3_ne [CharP F 2] (a c ra rc : Fin 3 → F) (Mc : Fin 3 → F[X])
    (hra : ∀ k, ra k ^ 2 = a k) (hrc : ∀ k, rc k ^ 2 = c k) (hi : ∃ k, a k ≠ 0 ∨ c k ≠ 0)
    (hS : ∑ k, Mc k * (C (ra k) + C (rc k) * X) = 0)
    (hzero : ∀ r : Fin 3 → F, ∑ k, C (r k) * Mc k = 0 → r = 0) : ∃ k, vecCross3 c a k ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨i, hi⟩ := hi
  have e : ∀ j, c i * a j = c j * a i := by
    intro j
    have h0 := hcon 0; have h1 := hcon 1; have h2 := hcon 2
    simp only [vecCross3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.isValue] <;>
      first | rfl | linear_combination h0 | linear_combination -h0 | linear_combination h1 |
        linear_combination -h1 | linear_combination h2 | linear_combination -h2
  have hpar : ∀ j, rc i * ra j = ra i * rc j := by
    intro j
    have := e j
    rw [← hrc i, ← hra j, ← hrc j, ← hra i] at this
    have h2 : (rc i * ra j - ra i * rc j) ^ 2 = 0 := by
      linear_combination (norm := char2_ring) this
    exact sub_eq_zero.mp (pow_eq_zero_iff (by norm_num) |>.mp h2)
  set P₀ := ∑ k, C (ra k) * Mc k
  set P₁ := ∑ k, C (rc k) * Mc k
  have hS' : P₀ + X * P₁ = 0 := by
    rw [← hS]; simp only [P₀, P₁, Fin.sum_univ_three]; ring
  have h01 : C (rc i) * P₀ = C (ra i) * P₁ := by
    simp only [P₀, P₁, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul, hpar k]
  have hX : (C (rc i) * X - C (ra i)) * P₁ = 0 := by
    linear_combination (norm := char2_ring) C (rc i) * hS' - h01
  have hne : C (rc i) * X - C (ra i) ≠ 0 := by
    intro h0
    have e1 := congrArg (fun p => coeff p 1) h0
    have e0 := congrArg (fun p => coeff p 0) h0
    simp at e1 e0
    rcases hi with h | h
    · apply h; rw [← hra i, e0]; ring
    · apply h; rw [← hrc i, e1]; ring
  have hP₁ : P₁ = 0 := (mul_eq_zero.mp hX).resolve_left hne
  have hP₀ : P₀ = 0 := by rw [hP₁, mul_zero, add_zero] at hS'; exact hS'
  have hra0 := congrFun (hzero ra hP₀) i
  have hrc0 := congrFun (hzero rc hP₁) i
  simp only [Pi.zero_apply] at hra0 hrc0
  rcases hi with h | h
  · apply h; rw [← hra i, hra0]; ring
  · apply h; rw [← hrc i, hrc0]; ring

/-- Abstract quartic curve through ten nodes. -/
structure NodeCurve (F : Type*) [Field F] (V : Type*) [AddCommGroup V] [Module F V] where
  w : Fin 10 → V
  x : Fin 10 → F
  κ : Fin 10 → F
  onC : (V →ₗ[F] F) → F[X]
  inj : Function.Injective x
  κ_ne : ∀ t, κ t ≠ 0
  deg : ∀ ℓ, (onC ℓ).natDegree ≤ 4
  node : ∀ ℓ t, ℓ (w t) = κ t * (onC ℓ).eval (x t)

namespace NodeCurve

variable {V : Type*} [AddCommGroup V] [Module F V] (K : NodeCurve F V)

/-- The node polynomial. -/
noncomputable def P : F[X] := ∏ t, (X - C (K.x t))

theorem curve_cross [CharP F 2] [IsAlgClosed F] (Λ M : V →ₗ[F] (Fin 3 → F))
    (hrel : ∀ t k l, Λ (K.w t) k * M (K.w t) l ^ 2 = Λ (K.w t) l * M (K.w t) k ^ 2)
    (hMind : ∀ ν : Fin 3 → F, (∀ t, ∑ k, ν k * M (K.w t) k = 0) → ν = 0)
    (hΛind : ∀ ν : Fin 3 → F, (∀ t, ∑ k, ν k * Λ (K.w t) k = 0) → ν = 0) :
    (∃ (Q : Fin 3 → Fin 3 → F) (g : Fin 10 → Fin 3 → F) (ρ : Fin 10 → F),
      (∃ y, quad3 Q y ≠ 0) ∧ (∀ t, quad3 Q (g t) = 0) ∧ ∀ t k, Λ (K.w t) k = ρ t * g t k ^ 2) ∨
    (∃ a c ra rc : Fin 3 → F, (∃ k, vecCross3 c a k ≠ 0) ∧ (∀ k, ra k ^ 2 = a k) ∧
      (∀ k, rc k ^ 2 = c k) ∧
      (∀ t, K.x t ^ 2 * ∑ k, c k * Λ (K.w t) k + ∑ k, a k * Λ (K.w t) k = 0) ∧
      (∀ t, ∑ k, (ra k + K.x t * rc k) * M (K.w t) k = 0) ∧
      (∀ k, (∑ l, C (c l) * K.onC (coordLin Λ l)) * K.onC (coordLin M k) ^ 2 +
          K.onC (coordLin Λ k) * (∑ l, C (rc l) * K.onC (coordLin M l)) ^ 2 =
        K.P * C (vecCross3 c a k))) := by
  classical
  have hκ0 := K.κ_ne
  let Λc : Fin 3 → F[X] := fun k => K.onC (coordLin Λ k)
  let Mc : Fin 3 → F[X] := fun k => K.onC (coordLin M k)
  have hΛn : ∀ t k, Λ (K.w t) k = K.κ t * (Λc k).eval (K.x t) := fun t k => K.node (coordLin Λ k) t
  have hMn : ∀ t k, M (K.w t) k = K.κ t * (Mc k).eval (K.x t) := fun t k => K.node (coordLin M k) t
  have hΛd : ∀ k, (Λc k).natDegree ≤ 4 := fun k => K.deg _
  have hMd : ∀ k, (Mc k).natDegree ≤ 4 := fun k => K.deg _
  let W : Fin 3 → Fin 3 → F[X] := fun k l => Λc k * Mc l ^ 2 + Λc l * Mc k ^ 2
  have hW : ∀ k l t, (W k l).eval (K.x t) = 0 := by
    intro k l t
    have h := hrel t k l
    rw [hΛn, hΛn, hMn, hMn] at h
    have : K.κ t ^ 3 * (W k l).eval (K.x t) = 0 := by
      simp only [W, eval_add, eval_mul, eval_pow]
      linear_combination (norm := char2_ring) h
    exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero 3 (hκ0 t))
  have hWd : ∀ k l, (W k l).natDegree ≤ 2 + 10 := by
    intro k l
    have e (a b : F[X]) (ha : a.natDegree ≤ 4) (hb : b.natDegree ≤ 4) :
        (a * b ^ 2).natDegree ≤ 12 :=
      natDegree_mul_le.trans (by have := natDegree_pow_le (p := b) (n := 2); omega)
    exact (natDegree_add_le _ _).trans (max_le (e _ _ (hΛd k) (hMd l)) (e _ _ (hΛd l) (hMd k)))
  choose V hV0 using fun k l => exists_mul_nodePoly K.x K.inj (W k l) (hW k l)
  have hV : ∀ k l, W k l = K.P * V k l := hV0
  have hP0 : K.P ≠ 0 := (monic_prod_of_monic _ _ fun t _ => monic_X_sub_C (K.x t)).ne_zero
  have hVd : ∀ k l, (V k l).natDegree ≤ 2 := fun k l => natDegree_quot_le (hV0 k l) (hWd k l)
  let v : Fin 3 → F[X] := ![V 1 2, V 2 0, V 0 1]
  have hvd : ∀ k, (v k).natDegree ≤ 2 := by intro k; fin_cases k <;> exact hVd _ _
  have hMv : ∑ k, Mc k ^ 2 * v k = 0 := by
    have : K.P * ∑ k, Mc k ^ 2 * v k = 0 := by
      simp only [Fin.sum_univ_three, v, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have e12 := hV 1 2; have e20 := hV 2 0; have e01 := hV 0 1
      simp only [W] at e12 e20 e01
      linear_combination (norm := char2_ring) Mc 0 ^ 2 * e12 + Mc 1 ^ 2 * e20 + Mc 2 ^ 2 * e01
    exact (mul_eq_zero.mp this).resolve_left hP0
  have hΛv : ∑ k, Λc k * v k = 0 := by
    have : K.P * ∑ k, Λc k * v k = 0 := by
      simp only [Fin.sum_univ_three, v, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have e12 := hV 1 2; have e20 := hV 2 0; have e01 := hV 0 1
      simp only [W] at e12 e20 e01
      linear_combination (norm := char2_ring) Λc 0 * e12 + Λc 1 * e20 + Λc 2 * e01
    exact (mul_eq_zero.mp this).resolve_left hP0
  choose ra hra using fun k => IsAlgClosed.exists_pow_nat_eq ((v k).coeff 0) (by norm_num : 0 < 2)
  choose rb hrb using fun k => IsAlgClosed.exists_pow_nat_eq ((v k).coeff 1) (by norm_num : 0 < 2)
  choose rc hrc using fun k => IsAlgClosed.exists_pow_nat_eq ((v k).coeff 2) (by norm_num : 0 < 2)
  have hvexp : ∀ k, v k = C (ra k) ^ 2 + C (rb k) ^ 2 * X + C (rc k) ^ 2 * X ^ 2 := by
    intro k
    conv_lhs => rw [quad_expand (v k) (hvd k)]
    rw [← hra k, ← hrb k, ← hrc k]; simp only [C_pow]
  set S₁ := ∑ k, Mc k * (C (ra k) + C (rc k) * X)
  set S₂ := ∑ k, C (rb k) * Mc k
  have hS : S₁ ^ 2 + X * S₂ ^ 2 = 0 := by
    rw [← hMv]
    simp only [S₁, S₂, Fin.sum_univ_three, hvexp]
    char2_ring
  obtain ⟨hS₁, hS₂⟩ := sq_add_X_mul_sq_eq_zero hS
  have hrb0 : rb = 0 := by
    apply hMind
    intro t
    have := congrArg (Polynomial.eval (K.x t)) hS₂
    simp only [S₂, eval_finsetSum, eval_mul, eval_C, eval_zero] at this
    simp only [hMn]
    calc ∑ k, rb k * (K.κ t * (Mc k).eval (K.x t)) =
        K.κ t * ∑ k, rb k * (Mc k).eval (K.x t) := by rw [Finset.mul_sum]; congr 1; ext k; ring
      _ = 0 := by rw [this, mul_zero]
  have hb0 : ∀ k, (v k).coeff 1 = 0 := by
    intro k; rw [← hrb k, hrb0]; simp
  have hnode : ∀ t, K.x t ^ 2 * ∑ k, (v k).coeff 2 * Λ (K.w t) k +
      ∑ k, (v k).coeff 0 * Λ (K.w t) k = 0 := by
    intro t
    have := congrArg (Polynomial.eval (K.x t)) hΛv
    have hv' : ∀ k, (v k).eval (K.x t) = (v k).coeff 0 + (v k).coeff 2 * K.x t ^ 2 := by
      intro k
      conv_lhs => rw [quad_expand (v k) (hvd k)]
      simp [hb0 k]
    simp only [eval_finsetSum, eval_mul, hv', eval_zero] at this
    simp only [hΛn]
    have e : K.x t ^ 2 * ∑ k, (v k).coeff 2 * (K.κ t * (Λc k).eval (K.x t)) +
        ∑ k, (v k).coeff 0 * (K.κ t * (Λc k).eval (K.x t)) =
        K.κ t * ∑ k, (Λc k).eval (K.x t) * ((v k).coeff 0 + (v k).coeff 2 * K.x t ^ 2) := by
      simp only [Fin.sum_univ_three]; ring
    rw [e, this, mul_zero]
  by_cases hV0 : ∃ k, (v k).coeff 0 ≠ 0 ∨ (v k).coeff 2 ≠ 0
  · right
    have hcr : ∃ k, vecCross3 (fun m => (v m).coeff 2) (fun m => (v m).coeff 0) k ≠ 0 := by
      refine exists_cross3_ne _ _ ra rc Mc hra hrc hV0 hS₁ (fun r hr => hMind r fun t => ?_)
      have := congrArg (Polynomial.eval (K.x t)) hr
      simp only [eval_finsetSum, eval_mul, eval_C, eval_zero] at this
      simp only [hMn]
      calc ∑ k, r k * (K.κ t * (Mc k).eval (K.x t)) =
          K.κ t * ∑ k, r k * (Mc k).eval (K.x t) := by rw [Finset.mul_sum]; congr 1; ext k; ring
        _ = 0 := by rw [this, mul_zero]
    refine ⟨fun k => (v k).coeff 0, fun k => (v k).coeff 2, ra, rc, hcr, hra, hrc, hnode, ?_, ?_⟩
    · intro t
      have := congrArg (Polynomial.eval (K.x t)) hS₁
      simp only [S₁, eval_finsetSum, eval_mul, eval_add, eval_C, eval_X, eval_zero] at this
      simp only [hMn]
      calc ∑ k, (ra k + K.x t * rc k) * (K.κ t * (Mc k).eval (K.x t)) =
          K.κ t * ∑ k, (Mc k).eval (K.x t) * (ra k + rc k * K.x t) := by
            rw [Finset.mul_sum]; congr 1; ext k; ring
        _ = 0 := by rw [this, mul_zero]
    · intro k
      have hsymV : ∀ l m, V l m = V m l := by
        intro l m
        have : K.P * (V l m - V m l) = 0 := by
          rw [mul_sub, ← hV, ← hV]; simp only [W]; ring
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hP0)
      have hdiagV : ∀ l, V l l = 0 := by
        intro l
        have : K.P * V l l = 0 := by
          rw [← hV]; simp only [W]; char2_ring
        exact (mul_eq_zero.mp this).resolve_left hP0
      have hvq : ∀ m, v m = C ((v m).coeff 0) + C ((v m).coeff 2) * X ^ 2 := by
        intro m
        conv_lhs => rw [quad_expand (v m) (hvd m)]
        rw [hb0 m]; simp
      have key : (∑ l, C ((v l).coeff 2) * Λc l) * Mc k ^ 2 +
          Λc k * (∑ l, C (rc l) * Mc l) ^ 2 = ∑ l, C ((v l).coeff 2) * W l k := by
        simp only [← hrc, C_pow, W, Fin.sum_univ_three]
        char2_ring
      have key2 : ∑ l, C ((v l).coeff 2) * W l k = K.P * C (vecCross3 (fun m => (v m).coeff 2)
          (fun m => (v m).coeff 0) k) := by
        simp only [hV]
        rw [show ∑ x, C ((v x).coeff 2) * (K.P * V x k) = K.P * ∑ x, C ((v x).coeff 2) * V x k by
          rw [Finset.mul_sum]; congr 1; ext x; ring]
        congr 1
        have hq : ∀ l m, (V l m).coeff 1 = 0 → (V l m).natDegree ≤ 2 →
            V l m = C ((V l m).coeff 0) + C ((V l m).coeff 2) * X ^ 2 := by
          intro l m h1 h2
          conv_lhs => rw [quad_expand (V l m) h2]
          rw [h1]; simp
        have h12 := hq 1 2 (hb0 0) (hVd 1 2)
        have h20 := hq 2 0 (hb0 1) (hVd 2 0)
        have h01 := hq 0 1 (hb0 2) (hVd 0 1)
        simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_three, vecCross3]
        fin_cases k
        · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
          rw [C_sub, C_mul, C_mul]
          linear_combination (norm := char2_ring) C ((V 1 2).coeff 2) * hdiagV 0 +
            C ((V 2 0).coeff 2) * hsymV 1 0 + C ((V 2 0).coeff 2) * h01 +
            C ((V 0 1).coeff 2) * h20
        · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
          rw [C_sub, C_mul, C_mul]
          linear_combination (norm := char2_ring) C ((V 1 2).coeff 2) * h01 +
            C ((V 2 0).coeff 2) * hdiagV 1 + C ((V 0 1).coeff 2) * hsymV 2 1 +
            C ((V 0 1).coeff 2) * h12
        · simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
          rw [C_sub, C_mul, C_mul]
          linear_combination (norm := char2_ring) C ((V 1 2).coeff 2) * hsymV 0 2 +
            C ((V 1 2).coeff 2) * h20 + C ((V 2 0).coeff 2) * h12 +
            C ((V 0 1).coeff 2) * hdiagV 2
      rw [key, key2]
  · left
    push Not at hV0
    have hv0 : ∀ k, v k = 0 := by
      intro k
      rw [quad_expand (v k) (hvd k), (hV0 k).1, (hV0 k).2, hb0 k]; simp
    have hWz : ∀ k l, Λc k * Mc l ^ 2 = Λc l * Mc k ^ 2 := by
      have z12 : W 1 2 = 0 := by rw [hV 1 2]; have := hv0 0; simp [v] at this; rw [this, mul_zero]
      have z20 : W 2 0 = 0 := by rw [hV 2 0]; have := hv0 1; simp [v] at this; rw [this, mul_zero]
      have z01 : W 0 1 = 0 := by rw [hV 0 1]; have := hv0 2; simp [v] at this; rw [this, mul_zero]
      simp only [W] at z12 z20 z01
      intro k l
      fin_cases k <;> fin_cases l <;> simp <;>
        first | linear_combination (norm := char2_ring) z12 | linear_combination (norm := char2_ring) z20 |
          linear_combination (norm := char2_ring) z01
    -- Bezout for the three curve polynomials
    have hG := EuclideanDomain.gcd_eq_gcd_ab (EuclideanDomain.gcd (Mc 0) (Mc 1)) (Mc 2)
    have hG1 := EuclideanDomain.gcd_eq_gcd_ab (Mc 0) (Mc 1)
    set G₁ := EuclideanDomain.gcd (Mc 0) (Mc 1)
    set G := EuclideanDomain.gcd G₁ (Mc 2)
    set s₀ := EuclideanDomain.gcdA (Mc 0) (Mc 1) * EuclideanDomain.gcdA G₁ (Mc 2)
    set s₁ := EuclideanDomain.gcdB (Mc 0) (Mc 1) * EuclideanDomain.gcdA G₁ (Mc 2)
    set s₂ := EuclideanDomain.gcdB G₁ (Mc 2)
    have hd : ∀ k, G ∣ Mc k := by
      intro k; fin_cases k
      · exact (EuclideanDomain.gcd_dvd_left _ _).trans (EuclideanDomain.gcd_dvd_left _ _)
      · exact (EuclideanDomain.gcd_dvd_left _ _).trans (EuclideanDomain.gcd_dvd_right _ _)
      · exact EuclideanDomain.gcd_dvd_right _ _
    have hG0 : G ≠ 0 := by
      intro h0
      obtain ⟨h1, h2⟩ := EuclideanDomain.gcd_eq_zero_iff.mp h0
      obtain ⟨h3, h4⟩ := EuclideanDomain.gcd_eq_zero_iff.mp h1
      have hz : ∀ t, M (K.w t) 0 = 0 := by intro t; rw [hMn, show Mc 0 = 0 from h3]; simp
      have := hMind (Pi.single 0 1) (fun t => by simp [Fin.sum_univ_three, hz])
      have := congrFun this 0
      simp at this
    let Mh : Fin 3 → F[X] := fun k => Mc k / G
    have hMh : ∀ k, Mc k = G * Mh k := fun k => (EuclideanDomain.mul_div_cancel' hG0 (hd k)).symm
    have hsum : s₀ * Mh 0 + s₁ * Mh 1 + s₂ * Mh 2 = 1 := by
      apply mul_left_cancel₀ hG0
      rw [mul_one]
      have e : G = s₀ * Mc 0 + s₁ * Mc 1 + s₂ * Mc 2 := by
        rw [hG]; nth_rw 1 [hG1]; simp only [s₀, s₁, s₂]; ring
      conv_rhs => rw [e, hMh 0, hMh 1, hMh 2]
      ring
    have hr : ∀ k l, Λc k * Mh l ^ 2 = Λc l * Mh k ^ 2 := by
      intro k l
      have := hWz k l
      rw [hMh l, hMh k] at this
      have : G ^ 2 * (Λc k * Mh l ^ 2 - Λc l * Mh k ^ 2) = 0 := by linear_combination this
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hG0))
    have hΛcc : ∀ k, Λc k = (s₀ ^ 2 * Λc 0 + s₁ ^ 2 * Λc 1 + s₂ ^ 2 * Λc 2) * Mh k ^ 2 := by
      intro k
      linear_combination (norm := char2_ring) Λc k * (s₀ * Mh 0 + s₁ * Mh 1 + s₂ * Mh 2 + 1) * hsum +
        s₀ ^ 2 * hr k 0 + s₁ ^ 2 * hr k 1 + s₂ ^ 2 * hr k 2
    set cc := s₀ ^ 2 * Λc 0 + s₁ ^ 2 * Λc 1 + s₂ ^ 2 * Λc 2
    have hcc : cc ≠ 0 := by
      intro h0
      have hz : ∀ t k, Λ (K.w t) k = 0 := by intro t k; rw [hΛn, hΛcc k, h0]; simp
      have := hΛind (Pi.single 0 1) (fun t => by simp [hz])
      have := congrFun this 0
      simp at this
    have hMhd : ∀ k, (Mh k).natDegree ≤ 2 := by
      intro k
      by_cases hk : Mh k = 0
      · rw [hk]; simp
      · have h1 := natDegree_mul hcc (pow_ne_zero 2 hk)
        rw [← hΛcc k, natDegree_pow] at h1
        have := hΛd k
        omega
    obtain ⟨Q, hQ, hQz⟩ := exists_conic (fun k => (Mh k).coeff 0) (fun k => (Mh k).coeff 1)
      (fun k => (Mh k).coeff 2)
    refine ⟨Q, fun t k => (Mh k).eval (K.x t), fun t => K.κ t * cc.eval (K.x t), hQ, fun t => ?_,
      fun t k => ?_⟩
    · convert hQz (K.x t) using 2
      funext k
      show (Mh k).eval (K.x t) = _
      conv_lhs => rw [quad_expand (Mh k) (hMhd k)]
      simp
    · show Λ (K.w t) k = K.κ t * cc.eval (K.x t) * (Mh k).eval (K.x t) ^ 2
      rw [hΛn, hΛcc k, eval_mul, eval_pow]; ring


end NodeCurve



end OctonionRank
