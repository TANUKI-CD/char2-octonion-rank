import OctonionRank.LowerBound.PairedQuadricSmoothGraph

/-! The nodes of a smooth side in a chart lie on the quartic curve
`x ↦ !![Φ₁(x), Φ₀(x); x Φ₁(x), x Φ₀(x)]`, and a `(3,1)` form vanishing at the ten nodes is a
multiple of the split equation (uniqueness of `F`). -/

namespace OctonionRank

open Module Matrix Polynomial Finset

variable {F : Type*} [Field F]

/-- Cubic pair of a pair of linear forms, the coefficients of `x² a + b` on `(1,x) ⊗ q`. -/
noncomputable def cubicOf (a b : Matrix (Fin 2) (Fin 2) F →ₗ[F] F) (j : Fin 2) : F[X] :=
  C (b (e2 0 j)) + C (b (e2 1 j)) * X + C (a (e2 0 j)) * X ^ 2 + C (a (e2 1 j)) * X ^ 3

theorem cubicOf_eval (a b : Matrix (Fin 2) (Fin 2) F →ₗ[F] F) (j : Fin 2) (x : F) :
    (cubicOf a b j).eval x = x ^ 2 * a (e2 0 j + x • e2 1 j) + b (e2 0 j + x • e2 1 j) := by
  simp [cubicOf]; ring

theorem cubicOf_natDegree (a b : Matrix (Fin 2) (Fin 2) F →ₗ[F] F) (j : Fin 2) :
    (cubicOf a b j).natDegree ≤ 3 := by
  unfold cubicOf; compute_degree!

theorem cubicOf_coeff (a b : Matrix (Fin 2) (Fin 2) F →ₗ[F] F) (j : Fin 2) :
    (cubicOf a b j).coeff 0 = b (e2 0 j) ∧ (cubicOf a b j).coeff 1 = b (e2 1 j) ∧
    (cubicOf a b j).coeff 2 = a (e2 0 j) ∧ (cubicOf a b j).coeff 3 = a (e2 1 j) := by
  simp [cubicOf, coeff_X, coeff_X_pow]

/-- A coordinate of a vector-valued linear map. -/
def coordLin {X : Type*} [AddCommGroup X] [Module F X] {n : ℕ} (L : X →ₗ[F] (Fin n → F)) (k : Fin n) :
    X →ₗ[F] F := (LinearMap.proj k).comp L

namespace SmoothNodes

variable (N : SmoothNodes F)

theorem phi_eq_cubicOf (j : Fin 2) : N.phi j = cubicOf (coordLin N.LP 0) (coordLin N.LP 1) j := rfl

/-- The quartic curve. -/
noncomputable def curveMat (x : F) : Matrix (Fin 2) (Fin 2) F :=
  !![(N.phi 1).eval x, (N.phi 0).eval x; x * (N.phi 1).eval x, x * (N.phi 0).eval x]

theorem phi1_node_ne [CharP F 2] [IsAlgClosed F] (hc : N.IsChart) (t : Fin 10) :
    (N.phi 1).eval (N.nx t) ≠ 0 := by
  intro h1
  have h0 : (N.phi 0).eval (N.nx t) = 0 := by
    have := N.node_f hc t; rw [h1, mul_zero, add_zero] at this; exact this
  obtain ⟨u, v, huv⟩ := (N.graph hc).1
  have := congrArg (Polynomial.eval (N.nx t)) huv
  simp [h0, h1] at this

theorem node_on_curve [CharP F 2] [IsAlgClosed F] (hc : N.IsChart) (t : Fin 10) :
    N.u t = (N.u t 0 0 / (N.phi 1).eval (N.nx t)) • N.curveMat (N.nx t) := by
  have h1 := N.phi1_node_ne hc t
  have hy : N.ny t = (N.phi 0).eval (N.nx t) / (N.phi 1).eval (N.nx t) := by
    rw [eq_div_iff h1]; linear_combination (norm := char2_ring) N.node_f hc t
  conv_lhs => rw [N.u_eq hc t]
  rw [hy]
  ext i j; fin_cases i <;> fin_cases j <;> simp [curveMat] <;> field_simp

/-- Uniqueness of the `(3,1)` split equation through the nodes. -/
theorem unique31 [CharP F 2] [IsAlgClosed F] (hc : N.IsChart)
    (a b : Matrix (Fin 2) (Fin 2) F →ₗ[F] F) (h : ∀ t, N.nx t ^ 2 * a (N.u t) + b (N.u t) = 0) :
    ∃ κ : F, cubicOf a b 0 = C κ * N.phi 0 ∧ cubicOf a b 1 = C κ * N.phi 1 := by
  obtain ⟨hcop, hinj⟩ := N.graph hc
  -- the restriction to the curve vanishes
  have hcurve : cubicOf a b 0 * N.phi 1 + cubicOf a b 1 * N.phi 0 = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hinj
    · intro t
      have h1 := N.phi1_node_ne hc t
      have ht := h t
      rw [N.node_on_curve hc t, map_smul, map_smul] at ht
      have hu0 : N.u t 0 0 ≠ 0 := hc.corner t
      have hcm : N.curveMat (N.nx t) = (N.phi 1).eval (N.nx t) • (e2 0 0 + N.nx t • e2 1 0) +
          (N.phi 0).eval (N.nx t) • (e2 0 1 + N.nx t • e2 1 1) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [curveMat, e2, Matrix.vecHead,
          Matrix.vecTail] <;> ring
      rw [hcm] at ht
      simp only [map_add, map_smul, smul_eq_mul] at ht
      simp only [eval_add, eval_mul, cubicOf_eval]
      simp only [map_add, map_smul, smul_eq_mul]
      have hk : N.u t 0 0 / (N.phi 1).eval (N.nx t) ≠ 0 := div_ne_zero hu0 h1
      have := (mul_eq_zero.mp (show N.u t 0 0 / (N.phi 1).eval (N.nx t) *
        (N.nx t ^ 2 * ((N.phi 1).eval (N.nx t) * (a (e2 0 0) + N.nx t * a (e2 1 0)) +
          (N.phi 0).eval (N.nx t) * (a (e2 0 1) + N.nx t * a (e2 1 1))) +
          ((N.phi 1).eval (N.nx t) * (b (e2 0 0) + N.nx t * b (e2 1 0)) +
          (N.phi 0).eval (N.nx t) * (b (e2 0 1) + N.nx t * b (e2 1 1)))) = 0 by
        linear_combination ht)).resolve_left hk
      linear_combination this
    · have h6 : (cubicOf a b 0 * N.phi 1 + cubicOf a b 1 * N.phi 0).natDegree ≤ 6 :=
        (natDegree_add_le _ _).trans (max_le
          (natDegree_mul_le.trans (add_le_add (cubicOf_natDegree a b 0) (N.phi_natDegree 1)))
          (natDegree_mul_le.trans (add_le_add (cubicOf_natDegree a b 1) (N.phi_natDegree 0))))
      simp; omega
  have hK : cubicOf a b 0 * N.phi 1 = cubicOf a b 1 * N.phi 0 := by
    have := eq_neg_of_add_eq_zero_left hcurve
    rw [this, CharTwo.neg_eq]
  -- one of the cubics has degree three
  have htop : (N.phi 0).coeff 3 ≠ 0 ∨ (N.phi 1).coeff 3 ≠ 0 := by
    rw [(N.phi_coeff 0).2.2.2, (N.phi_coeff 1).2.2.2]; exact hc.topP
  rcases htop with h0 | h0
  · have hdvd : N.phi 0 ∣ cubicOf a b 0 := by
      have : N.phi 0 ∣ cubicOf a b 0 * N.phi 1 := ⟨cubicOf a b 1, by rw [hK, mul_comm]⟩
      exact hcop.dvd_of_dvd_mul_right this
    obtain ⟨r, hr⟩ := hdvd
    have hdeg0 : (N.phi 0).natDegree = 3 :=
      le_antisymm (N.phi_natDegree 0) (le_natDegree_of_ne_zero h0)
    have hp0 : N.phi 0 ≠ 0 := fun h => h0 (by rw [h, coeff_zero])
    have hr0 : r.natDegree = 0 := by
      by_cases hr' : r = 0
      · rw [hr']; simp
      · have := natDegree_mul hp0 hr'
        rw [← hr] at this
        have := cubicOf_natDegree a b 0
        omega
    refine ⟨r.coeff 0, ?_, ?_⟩
    · rw [hr, mul_comm, ← eq_C_of_natDegree_eq_zero hr0]
    · rw [hr] at hK
      have : N.phi 0 * (r * N.phi 1) = N.phi 0 * cubicOf a b 1 := by linear_combination hK
      have := mul_left_cancel₀ hp0 this
      rw [eq_C_of_natDegree_eq_zero hr0] at this
      rw [← this]
  · have hdvd : N.phi 1 ∣ cubicOf a b 1 := by
      have : N.phi 1 ∣ cubicOf a b 1 * N.phi 0 := ⟨cubicOf a b 0, by rw [← hK, mul_comm]⟩
      exact hcop.symm.dvd_of_dvd_mul_right this
    obtain ⟨r, hr⟩ := hdvd
    have hdeg1 : (N.phi 1).natDegree = 3 :=
      le_antisymm (N.phi_natDegree 1) (le_natDegree_of_ne_zero h0)
    have hp1 : N.phi 1 ≠ 0 := fun h => h0 (by rw [h, coeff_zero])
    have hr0 : r.natDegree = 0 := by
      by_cases hr' : r = 0
      · rw [hr']; simp
      · have := natDegree_mul hp1 hr'
        rw [← hr] at this
        have := cubicOf_natDegree a b 1
        omega
    refine ⟨r.coeff 0, ?_, ?_⟩
    · rw [hr] at hK
      have : N.phi 1 * (r * N.phi 0) = N.phi 1 * cubicOf a b 0 := by linear_combination -hK
      have := mul_left_cancel₀ hp1 this
      rw [eq_C_of_natDegree_eq_zero hr0] at this
      rw [← this]
    · rw [hr, mul_comm, ← eq_C_of_natDegree_eq_zero hr0]

end SmoothNodes

end OctonionRank
