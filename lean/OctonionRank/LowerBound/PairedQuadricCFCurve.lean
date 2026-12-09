import OctonionRank.LowerBound.PairedQuadricSmoothCurve

/-! Polynomial lemmas for the comparison of a smooth side with a paired side of common-factor
type, along the quartic curve through the ten nodes. -/

namespace OctonionRank

open Module Matrix Polynomial Finset

variable {F : Type*} [Field F]

/-- A polynomial vanishing at ten distinct points is a multiple of their node polynomial. -/
theorem exists_mul_nodePoly (x : Fin 10 → F) (hx : Function.Injective x) (W : F[X])
    (hW : ∀ t, W.eval (x t) = 0) :
    ∃ V : F[X], W = (∏ t, (X - C (x t))) * V := by
  set P := ∏ t, (X - C (x t))
  have hPm : P.Monic := monic_prod_of_monic _ _ fun t _ => monic_X_sub_C (x t)
  have hP0 : P ≠ 0 := hPm.ne_zero
  have hPdeg : P.natDegree = 10 := by
    rw [natDegree_prod_of_monic _ _ fun t _ => monic_X_sub_C (x t)]; simp
  refine ⟨W /ₘ P, ?_⟩
  have hmod := modByMonic_add_div W P
  have hr : W %ₘ P = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hx
    · intro t
      have hPt : P.eval (x t) = 0 := by
        rw [eval_prod]; exact prod_eq_zero (mem_univ t) (by simp)
      have := congrArg (Polynomial.eval (x t)) hmod
      rw [eval_add, eval_mul, hPt, zero_mul, add_zero, hW t] at this
      exact this
    · have := natDegree_modByMonic_lt W hPm (by intro h; rw [h] at hPdeg; simp at hPdeg)
      simp; omega
  rw [hr, zero_add] at hmod
  exact hmod.symm

theorem natDegree_quot_le {x : Fin 10 → F} {W V : F[X]} (h : W = (∏ t, (X - C (x t))) * V)
    {n : ℕ} (hW : W.natDegree ≤ n + 10) : V.natDegree ≤ n := by
  have hPm : (∏ t, (X - C (x t))).Monic := monic_prod_of_monic _ _ fun t _ => monic_X_sub_C (x t)
  have hPdeg : (∏ t, (X - C (x t))).natDegree = 10 := by
    rw [natDegree_prod_of_monic _ _ fun t _ => monic_X_sub_C (x t)]; simp
  by_cases hV : V = 0
  · rw [hV]; simp
  · rw [h, hPm.natDegree_mul' hV, hPdeg] at hW
    omega

/-- Parity: `S₁² + X S₂² = 0` forces `S₂ = 0` (and then `S₁ = 0`). -/
theorem sq_add_X_mul_sq_eq_zero [CharP F 2] {S₁ S₂ : F[X]} (h : S₁ ^ 2 + X * S₂ ^ 2 = 0) :
    S₁ = 0 ∧ S₂ = 0 := by
  have h' : S₁ ^ 2 = X * S₂ ^ 2 := by
    have := eq_neg_of_add_eq_zero_left h; rw [this, CharTwo.neg_eq]
  by_cases h2 : S₂ = 0
  · rw [h2] at h'; simp at h'; exact ⟨h', h2⟩
  · exfalso
    have h1 : S₁ ≠ 0 := by
      intro h1; rw [h1] at h'; simp at h'
      exact h2 h'
    have := congrArg natDegree h'
    rw [natDegree_pow, natDegree_mul X_ne_zero (pow_ne_zero 2 h2), natDegree_pow, natDegree_X] at this
    omega

theorem quad_expand (p : F[X]) (h : p.natDegree ≤ 2) :
    p = C (p.coeff 0) + C (p.coeff 1) * X + C (p.coeff 2) * X ^ 2 := by
  ext n
  simp only [coeff_add, coeff_C, coeff_C_mul, coeff_X, coeff_X_pow]
  rcases n with _ | _ | _ | n
  · simp
  · simp
  · simp
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp

/-- The quadratic form with coefficient matrix `Q`. -/
def quad3 (Q : Fin 3 → Fin 3 → F) (y : Fin 3 → F) : F := ∑ k, ∑ l, Q k l * y k * y l

/-- Cross product in `F³`. -/
def vecCross3 (a b : Fin 3 → F) : Fin 3 → F :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

/-- Determinant of three vectors. -/
def det3 (a b c : Fin 3 → F) : F :=
  a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0) + a 2 * (b 0 * c 1 - b 1 * c 0)

/-- Points of a conic parametrized by a quadratic vector polynomial: there is a nonzero quadratic
form vanishing on them. -/
theorem exists_conic (n₀ n₁ n₂ : Fin 3 → F) :
    ∃ Q : Fin 3 → Fin 3 → F, (∃ y, quad3 Q y ≠ 0) ∧
      ∀ x : F, quad3 Q (fun k => n₀ k + n₁ k * x + n₂ k * x ^ 2) = 0 := by
  by_cases hΔ : det3 n₀ n₁ n₂ = 0
  · -- the three coefficient vectors lie in a plane
    have : (Matrix.of ![n₀, n₁, n₂]).det = 0 := by
      rw [Matrix.det_fin_three]; simp [det3] at hΔ ⊢; linear_combination hΔ
    obtain ⟨ν, hν0, hν⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr this
    have h0 := congrFun hν 0; have h1 := congrFun hν 1; have h2 := congrFun hν 2
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0 h1 h2
    obtain ⟨k, hk⟩ : ∃ k, ν k ≠ 0 := by
      by_contra h; push Not at h; exact hν0 (funext h)
    refine ⟨fun k l => ν k * ν l, ⟨Pi.single k 1, ?_⟩, fun x => ?_⟩
    · simp [quad3, Fin.sum_univ_three, Pi.single_apply]
      fin_cases k <;> simp_all
    · simp only [quad3, Fin.sum_univ_three]
      linear_combination (ν 0 * n₀ 0 + ν 1 * n₀ 1 + ν 2 * n₀ 2 + (ν 0 * n₁ 0 + ν 1 * n₁ 1 +
        ν 2 * n₁ 2) * x + (ν 0 * n₂ 0 + ν 1 * n₂ 1 + ν 2 * n₂ 2) * x ^ 2) * (h0 + h1 * x +
        h2 * x ^ 2)
  · let α := vecCross3 n₂ n₀
    let β := vecCross3 n₁ n₂
    let γ := vecCross3 n₀ n₁
    refine ⟨fun k l => α k * α l - β k * γ l, ⟨n₁, ?_⟩, fun x => ?_⟩
    · have : quad3 (fun k l => α k * α l - β k * γ l) n₁ = det3 n₀ n₁ n₂ ^ 2 := by
        simp only [quad3, Fin.sum_univ_three, α, β, γ, vecCross3, det3]
        simp
        ring
      rw [this]; exact pow_ne_zero 2 hΔ
    · simp only [quad3, Fin.sum_univ_three, α, β, γ, vecCross3]
      simp
      ring

namespace SmoothNodes

variable (N : SmoothNodes F)

/-- A linear form restricted to the quartic curve. -/
noncomputable def onCurve (ℓ : Matrix (Fin 2) (Fin 2) F →ₗ[F] F) : F[X] :=
  C (ℓ (e2 0 0)) * N.phi 1 + C (ℓ (e2 0 1)) * N.phi 0 + C (ℓ (e2 1 0)) * (X * N.phi 1) +
    C (ℓ (e2 1 1)) * (X * N.phi 0)

theorem eval_onCurve (ℓ : Matrix (Fin 2) (Fin 2) F →ₗ[F] F) (x : F) :
    (N.onCurve ℓ).eval x = ℓ (N.curveMat x) := by
  rw [lin_mat2 ℓ (N.curveMat x)]
  simp [onCurve, curveMat]
  ring

theorem natDegree_onCurve (ℓ : Matrix (Fin 2) (Fin 2) F →ₗ[F] F) : (N.onCurve ℓ).natDegree ≤ 4 := by
  have h0 := N.phi_natDegree 0
  have h1 := N.phi_natDegree 1
  unfold onCurve
  have hX (p : F[X]) (hp : p.natDegree ≤ 3) : (X * p).natDegree ≤ 4 :=
    natDegree_mul_le.trans (by rw [natDegree_X]; omega)
  refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le
    ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)) ?_)
  · exact natDegree_C_mul_le _ _ |>.trans (by omega)
  · exact natDegree_C_mul_le _ _ |>.trans (by omega)
  · exact natDegree_C_mul_le _ _ |>.trans (hX _ h1)
  · exact natDegree_C_mul_le _ _ |>.trans (hX _ h0)

theorem node_value [CharP F 2] [IsAlgClosed F] (hc : N.IsChart)
    (ℓ : Matrix (Fin 2) (Fin 2) F →ₗ[F] F) (t : Fin 10) :
    ℓ (N.u t) = (N.u t 0 0 / (N.phi 1).eval (N.nx t)) * (N.onCurve ℓ).eval (N.nx t) := by
  rw [eval_onCurve, ← smul_eq_mul, ← map_smul, ← N.node_on_curve hc t]

theorem node_scale_ne [CharP F 2] [IsAlgClosed F] (hc : N.IsChart) (t : Fin 10) :
    N.u t 0 0 / (N.phi 1).eval (N.nx t) ≠ 0 :=
  div_ne_zero (hc.corner t) (N.phi1_node_ne hc t)

/-- Square roots in an algebraically closed field. -/
theorem exists_sqrt [IsAlgClosed F] (a : F) : ∃ r : F, r ^ 2 = a :=
  IsAlgClosed.exists_pow_nat_eq a (by norm_num)

/-- Dichotomy for a smooth side paired with a common-factor side, on the curve of nodes. -/
theorem cf_dichotomy [CharP F 2] [IsAlgClosed F] (hc : N.IsChart)
    (Λ M : Matrix (Fin 2) (Fin 2) F →ₗ[F] (Fin 3 → F))
    (hrel : ∀ t k l, Λ (N.u t) k * M (N.u t) l ^ 2 = Λ (N.u t) l * M (N.u t) k ^ 2)
    (hMind : ∀ ν : Fin 3 → F, (∀ t, ∑ k, ν k * M (N.u t) k = 0) → ν = 0)
    (hΛind : ∀ ν : Fin 3 → F, (∀ t, ∑ k, ν k * Λ (N.u t) k = 0) → ν = 0) :
    (∃ Θ : (Fin 3 → F) →ₗ[F] (Fin 2 → F), ∀ u, N.LP u = Θ (Λ u)) ∨
    (∃ (Q : Fin 3 → Fin 3 → F) (g : Fin 10 → Fin 3 → F) (ρ : Fin 10 → F),
      (∃ y, quad3 Q y ≠ 0) ∧ (∀ t, quad3 Q (g t) = 0) ∧ ∀ t k, Λ (N.u t) k = ρ t * g t k ^ 2) := by
  classical
  obtain ⟨hcop, hinj⟩ := N.graph hc
  set κ : Fin 10 → F := fun t => N.u t 0 0 / (N.phi 1).eval (N.nx t) with hκ
  have hκ0 : ∀ t, κ t ≠ 0 := N.node_scale_ne hc
  let Λc : Fin 3 → F[X] := fun k => N.onCurve (coordLin Λ k)
  let Mc : Fin 3 → F[X] := fun k => N.onCurve (coordLin M k)
  have hΛn : ∀ t k, Λ (N.u t) k = κ t * (Λc k).eval (N.nx t) := fun t k =>
    N.node_value hc (coordLin Λ k) t
  have hMn : ∀ t k, M (N.u t) k = κ t * (Mc k).eval (N.nx t) := fun t k =>
    N.node_value hc (coordLin M k) t
  have hΛd : ∀ k, (Λc k).natDegree ≤ 4 := fun k => N.natDegree_onCurve _
  have hMd : ∀ k, (Mc k).natDegree ≤ 4 := fun k => N.natDegree_onCurve _
  -- the cross relation on the curve
  let W : Fin 3 → Fin 3 → F[X] := fun k l => Λc k * Mc l ^ 2 + Λc l * Mc k ^ 2
  have hW : ∀ k l t, (W k l).eval (N.nx t) = 0 := by
    intro k l t
    have h := hrel t k l
    rw [hΛn, hΛn, hMn, hMn] at h
    have : κ t ^ 3 * (W k l).eval (N.nx t) = 0 := by
      simp only [W, eval_add, eval_mul, eval_pow]
      linear_combination (norm := char2_ring) h
    exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero 3 (hκ0 t))
  have hWd : ∀ k l, (W k l).natDegree ≤ 2 + 10 := by
    intro k l
    have e (a b : F[X]) (ha : a.natDegree ≤ 4) (hb : b.natDegree ≤ 4) :
        (a * b ^ 2).natDegree ≤ 12 :=
      natDegree_mul_le.trans (by have := natDegree_pow_le (p := b) (n := 2); omega)
    exact (natDegree_add_le _ _).trans (max_le (e _ _ (hΛd k) (hMd l)) (e _ _ (hΛd l) (hMd k)))
  choose V hV using fun k l => exists_mul_nodePoly N.nx hinj (W k l) (hW k l)
  set P := ∏ t, (X - C (N.nx t)) with hP
  have hP0 : P ≠ 0 := (monic_prod_of_monic _ _ fun t _ => monic_X_sub_C (N.nx t)).ne_zero
  have hVd : ∀ k l, (V k l).natDegree ≤ 2 := fun k l => natDegree_quot_le (hV k l) (hWd k l)
  let v : Fin 3 → F[X] := ![V 1 2, V 2 0, V 0 1]
  have hvd : ∀ k, (v k).natDegree ≤ 2 := by intro k; fin_cases k <;> exact hVd _ _
  -- the two contractions
  have hMv : ∑ k, Mc k ^ 2 * v k = 0 := by
    have : P * ∑ k, Mc k ^ 2 * v k = 0 := by
      have e := fun k l => hV k l
      simp only [Fin.sum_univ_three, v, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have e12 := hV 1 2; have e20 := hV 2 0; have e01 := hV 0 1
      simp only [W] at e12 e20 e01
      linear_combination (norm := char2_ring) Mc 0 ^ 2 * e12 + Mc 1 ^ 2 * e20 + Mc 2 ^ 2 * e01
    exact (mul_eq_zero.mp this).resolve_left hP0
  have hΛv : ∑ k, Λc k * v k = 0 := by
    have : P * ∑ k, Λc k * v k = 0 := by
      simp only [Fin.sum_univ_three, v, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have e12 := hV 1 2; have e20 := hV 2 0; have e01 := hV 0 1
      simp only [W] at e12 e20 e01
      linear_combination (norm := char2_ring) Λc 0 * e12 + Λc 1 * e20 + Λc 2 * e01
    exact (mul_eq_zero.mp this).resolve_left hP0
  -- coefficients and square roots
  choose ra hra using fun k => exists_sqrt ((v k).coeff 0)
  choose rb hrb using fun k => exists_sqrt ((v k).coeff 1)
  choose rc hrc using fun k => exists_sqrt ((v k).coeff 2)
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
  have hS₂ := (sq_add_X_mul_sq_eq_zero hS).2
  have hrb0 : rb = 0 := by
    apply hMind
    intro t
    have := congrArg (Polynomial.eval (N.nx t)) hS₂
    simp only [S₂, eval_finsetSum, eval_mul, eval_C, eval_zero] at this
    simp only [hMn]
    calc ∑ k, rb k * (κ t * (Mc k).eval (N.nx t)) =
        κ t * ∑ k, rb k * (Mc k).eval (N.nx t) := by rw [Finset.mul_sum]; congr 1; ext k; ring
      _ = 0 := by rw [this, mul_zero]
  have hb0 : ∀ k, (v k).coeff 1 = 0 := by
    intro k; rw [← hrb k, hrb0]; simp
  -- the linear relation along the curve
  have hnode : ∀ t, N.nx t ^ 2 * ∑ k, (v k).coeff 2 * Λ (N.u t) k +
      ∑ k, (v k).coeff 0 * Λ (N.u t) k = 0 := by
    intro t
    have := congrArg (Polynomial.eval (N.nx t)) hΛv
    have hv' : ∀ k, (v k).eval (N.nx t) =
        (v k).coeff 0 + (v k).coeff 2 * N.nx t ^ 2 := by
      intro k
      conv_lhs => rw [quad_expand (v k) (hvd k)]
      simp [hb0 k]
    simp only [eval_finsetSum, eval_mul, hv', eval_zero] at this
    simp only [hΛn]
    have e : N.nx t ^ 2 * ∑ k, (v k).coeff 2 * (κ t * (Λc k).eval (N.nx t)) +
        ∑ k, (v k).coeff 0 * (κ t * (Λc k).eval (N.nx t)) =
        κ t * ∑ k, (Λc k).eval (N.nx t) * ((v k).coeff 0 + (v k).coeff 2 * N.nx t ^ 2) := by
      simp only [Fin.sum_univ_three]; ring
    rw [e, this, mul_zero]
  by_cases hV0 : ∃ k, (v k).coeff 0 ≠ 0 ∨ (v k).coeff 2 ≠ 0
  · left
    let la : Matrix (Fin 2) (Fin 2) F →ₗ[F] F := ∑ k, (v k).coeff 2 • coordLin Λ k
    let lb : Matrix (Fin 2) (Fin 2) F →ₗ[F] F := ∑ k, (v k).coeff 0 • coordLin Λ k
    have hla : ∀ u, la u = ∑ k, (v k).coeff 2 * Λ u k := by
      intro u; simp [la, coordLin]
    have hlb : ∀ u, lb u = ∑ k, (v k).coeff 0 * Λ u k := by
      intro u; simp [lb, coordLin]
    obtain ⟨κ₀, h₀, h₁⟩ := N.unique31 hc la lb (fun t => by rw [hla, hlb]; exact hnode t)
    have hκ₀ : κ₀ ≠ 0 := by
      intro hz
      rw [hz, C_0, zero_mul] at h₀ h₁
      have haz : ∀ i j, la (e2 i j) = 0 := by
        intro i j
        have hj : cubicOf la lb j = 0 := by fin_cases j; exacts [h₀, h₁]
        obtain ⟨c0, c1, c2, c3⟩ := cubicOf_coeff la lb j
        rw [hj, coeff_zero] at c0 c1 c2 c3
        fin_cases i; exacts [c2.symm, c3.symm]
      have hbz : ∀ i j, lb (e2 i j) = 0 := by
        intro i j
        have hj : cubicOf la lb j = 0 := by fin_cases j; exacts [h₀, h₁]
        obtain ⟨c0, c1, c2, c3⟩ := cubicOf_coeff la lb j
        rw [hj, coeff_zero] at c0 c1 c2 c3
        fin_cases i; exacts [c0.symm, c1.symm]
      have hla0 : ∀ u, la u = 0 := by
        intro u; rw [lin_mat2 la u]; simp only [haz, smul_zero, add_zero]
      have hlb0 : ∀ u, lb u = 0 := by
        intro u; rw [lin_mat2 lb u]; simp only [hbz, smul_zero, add_zero]
      have hc0 := hΛind (fun k => (v k).coeff 2) (fun t => by rw [← hla]; exact hla0 _)
      have ha0 := hΛind (fun k => (v k).coeff 0) (fun t => by rw [← hlb]; exact hlb0 _)
      obtain ⟨k, hk⟩ := hV0
      rcases hk with hk | hk
      · exact hk (congrFun ha0 k)
      · exact hk (congrFun hc0 k)
    let Θ : (Fin 3 → F) →ₗ[F] (Fin 2 → F) :=
      { toFun := fun z => ![κ₀⁻¹ * ∑ k, (v k).coeff 2 * z k, κ₀⁻¹ * ∑ k, (v k).coeff 0 * z k]
        map_add' := fun z w => by
          funext i; fin_cases i <;> simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun r z => by
          funext i; fin_cases i <;> simp [Finset.mul_sum] <;> apply Finset.sum_congr rfl <;>
            intro k _ <;> ring }
    refine ⟨Θ, fun u => ?_⟩
    have hbasis : ∀ i j, N.LP (e2 i j) = Θ (Λ (e2 i j)) := by
      intro i j
      have hj : cubicOf la lb j = C κ₀ * N.phi j := by fin_cases j; exacts [h₀, h₁]
      obtain ⟨c0, c1, c2, c3⟩ := cubicOf_coeff la lb j
      obtain ⟨p0, p1, p2, p3⟩ := N.phi_coeff j
      rw [hj, coeff_C_mul] at c0 c1 c2 c3
      funext k
      simp only [Θ, LinearMap.coe_mk, AddHom.coe_mk]
      rw [← hla, ← hlb]
      fin_cases i <;> fin_cases k <;> simp
      · rw [← c2, p2]; field_simp
      · rw [← c0, p0]; field_simp
      · rw [← c3, p3]; field_simp
      · rw [← c1, p1]; field_simp
    rw [lin_mat2 N.LP u, lin_mat2 Λ u]
    simp only [map_add, map_smul, hbasis]
  · right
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
      have hz : ∀ t, M (N.u t) 0 = 0 := by intro t; rw [hMn, show Mc 0 = 0 from h3]; simp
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
      have hz : ∀ t k, Λ (N.u t) k = 0 := by intro t k; rw [hΛn, hΛcc k, h0]; simp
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
    refine ⟨Q, fun t k => (Mh k).eval (N.nx t), fun t => κ t * cc.eval (N.nx t), hQ, fun t => ?_,
      fun t k => ?_⟩
    · convert hQz (N.nx t) using 2
      funext k
      show (Mh k).eval (N.nx t) = _
      conv_lhs => rw [quad_expand (Mh k) (hMhd k)]
      simp
    · show Λ (N.u t) k = κ t * cc.eval (N.nx t) * (Mh k).eval (N.nx t) ^ 2
      rw [hΛn, hΛcc k, eval_mul, eval_pow]; ring

end SmoothNodes

end OctonionRank
