import OctonionRank.LowerBound.ConePairFinal

/-! Comparison of two cone sides with the same nodes. If two node data share their cone
coordinates and the first is in a ruling chart, the last diagonal coefficients agree at every
node: the first splitting equations force `A₂ = μ A`, `B₂ = μ B`, so `L₂₃ = μ L₁₃ + δ c`; the
second splitting equations then give `δ = 0` (value at the double root `z` of `A`) and `μ = 1`
(derivative at `z`). -/

namespace OctonionRank

open Module Matrix RegularSide Polynomial

variable {F : Type*} [Field F]

namespace ConeNodes

theorem B_coeffs (N : ConeNodes F) :
    N.B.coeff 0 = N.L (Pi.single 2 1) 2 ∧ N.B.coeff 1 = N.L (Pi.single 1 1) 2 ∧
      N.B.coeff 2 = N.L (Pi.single 3 1) 2 + N.L (Pi.single 2 1) 3 ∧
      N.B.coeff 3 = N.L (Pi.single 1 1) 3 ∧ N.B.coeff 4 = N.L (Pi.single 3 1) 3 := by
  simp only [B, fp, coeff_add, coeff_C, coeff_C_mul, coeff_X, coeff_X_pow,
    coeff_X_pow_mul', mul_add]
  simp

theorem fp_eval (N : ConeNodes F) (j : Fin 4) (x : F) :
    (N.fp j).eval x = N.L (Pi.single 2 1) j + N.L (Pi.single 1 1) j * x +
      N.L (Pi.single 3 1) j * x ^ 2 := by
  simp [fp]

/-- Two node data with the same nodes, the first in a ruling chart, have the same last
diagonal coefficient at every node. -/
theorem compare_last [CharP F 2] [IsAlgClosed F] (N₁ N₂ : ConeNodes F)
    (hw : ∀ t, N₂.w t = N₁.w t) (hα3 : N₁.α 3 ≠ 0) (hc : ∀ t, N₁.w t 2 ≠ 0)
    (hinj : Function.Injective N₁.nx) (hAB : ∀ z, N₁.A.eval z = 0 → N₁.B.eval z ≠ 0) (t : Fin 10) :
    N₂.L (N₂.w t) 3 = N₁.L (N₁.w t) 3 := by
  classical
  have hx : ∀ t, N₂.nx t = N₁.nx t := fun t => by simp [nx, hw]
  have ha : ∀ t, N₂.na t = N₁.na t := fun t => by simp [na, hw]
  have hc₂ : ∀ t, N₂.w t 2 ≠ 0 := fun t => by rw [hw]; exact hc t
  have hB₁ : ∀ t, N₁.B.eval (N₁.nx t) = N₁.A.eval (N₁.nx t) * N₁.na t := by
    intro t; linear_combination (norm := char2_ring) N₁.node_eq1 t (hc t)
  have hB₂ : ∀ t, N₂.B.eval (N₁.nx t) = N₂.A.eval (N₁.nx t) * N₁.na t := by
    intro t; have := N₂.node_eq1 t (hc₂ t); rw [hx, ha] at this
    linear_combination (norm := char2_ring) this
  -- first splitting equations
  have hP : N₂.A * N₁.B + N₁.A * N₂.B = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hinj
    · intro t
      simp only [eval_add, eval_mul, hB₁ t, hB₂ t]
      char2_ring
    · simp only [Fintype.card_fin]
      have : (N₂.A * N₁.B + N₁.A * N₂.B).natDegree ≤ 6 :=
        natDegree_add_le_of_degree_le
          ((natDegree_mul_le_of_le N₂.A_natDegree N₁.B_natDegree).trans (by omega))
          ((natDegree_mul_le_of_le N₁.A_natDegree N₂.B_natDegree).trans (by omega))
      omega
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (N₁.α 2 / N₁.α 3) (by norm_num : 0 < 2)
  have hz' : N₁.α 3 * z ^ 2 = N₁.α 2 := by rw [hz]; field_simp
  have hAz : N₁.A.eval z = 0 := by
    simp only [A, eval_add, eval_C, eval_mul, eval_pow, eval_X]
    linear_combination (norm := char2_ring) hz'
  have hBz := hAB z hAz
  have hA2z : N₂.A.eval z = 0 := by
    have := congrArg (fun p => Polynomial.eval z p) hP
    simp only [eval_add, eval_mul, hAz, zero_mul, add_zero, eval_zero] at this
    exact (mul_eq_zero.mp this).resolve_right hBz
  set μ := N₂.α 3 / N₁.α 3 with hμ
  have hα3' : N₂.α 3 = μ * N₁.α 3 := by rw [hμ]; field_simp
  have hα2' : N₂.α 2 = μ * N₁.α 2 := by
    simp only [A, eval_add, eval_C, eval_mul, eval_pow, eval_X] at hA2z
    linear_combination (norm := char2_ring) hA2z - z ^ 2 * hα3' - μ * hz'
  have hA₂ : N₂.A = C μ * N₁.A := by
    simp only [A, hα3', hα2', C_mul]; ring
  have hA₁ne : N₁.A ≠ 0 := by
    intro h; apply hα3
    have := congrArg (fun p => p.coeff 2) h
    simpa [A, coeff_X_pow] using this
  have hB₂ : N₂.B = C μ * N₁.B := by
    rw [hA₂] at hP
    have : N₁.A * (C μ * N₁.B + N₂.B) = 0 := by linear_combination hP
    have := (mul_eq_zero.mp this).resolve_left hA₁ne
    linear_combination (norm := char2_ring) this
  -- coefficients of the last row
  obtain ⟨b0, b1, b2, b3, b4⟩ := N₂.B_coeffs
  obtain ⟨b0', b1', b2', b3', b4'⟩ := N₁.B_coeffs
  have hcoef := fun n => congrArg (fun p => p.coeff n) hB₂
  have c3 := hcoef 3; have c4 := hcoef 4
  simp only [coeff_C_mul] at c3 c4
  rw [b3, b3'] at c3; rw [b4, b4'] at c4
  set δ := N₂.L (Pi.single 2 1) 3 - μ * N₁.L (Pi.single 2 1) 3 with hδ
  -- the last diagonal coefficients at a node
  have hT : ∀ t, N₂.na t * N₂.α 3 + (N₂.fp 3).eval (N₂.nx t) =
      μ * (N₁.na t * N₁.α 3 + (N₁.fp 3).eval (N₁.nx t)) + δ := by
    intro t
    rw [hx, ha, fp_eval, fp_eval, c3, c4, hα3', hδ]; ring
  -- second splitting equations
  set u : F[X] := C (N₂.α 1 - μ * N₁.α 1) + C (N₂.α 0 - μ * N₁.α 0) * X ^ 2 + C (1 + μ) * X
    with hu
  set G : F[X] := ((N₂.fp 1 - C μ * N₁.fp 1) + X ^ 2 * (N₂.fp 0 - C μ * N₁.fp 0)) with hG
  have hP2 : N₁.A * (u * N₁.B + G * N₁.A) + C δ * N₁.B ^ 2 = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hinj
    · intro t
      have e1 := N₁.node_eq2 t (hc t)
      have e2 := N₂.node_eq2 t (hc₂ t)
      rw [hx, ha] at e2
      have hTt := hT t
      rw [hx, ha] at hTt
      simp only [hu, hG, eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_sub, hB₁ t]
      linear_combination (norm := char2_ring) N₁.A.eval (N₁.nx t) ^ 2 *
        (e2 + μ * e1 + N₁.na t ^ 2 * hTt)
    · simp only [Fintype.card_fin]
      have du : u.natDegree ≤ 2 := by rw [hu]; compute_degree
      have dg : ∀ j, (N₂.fp j - C μ * N₁.fp j).natDegree ≤ 2 := fun j =>
        (natDegree_sub_le _ _).trans (max_le (N₂.fp_natDegree j)
          ((natDegree_C_mul_le _ _).trans (N₁.fp_natDegree j)))
      have dX2 : (X ^ 2 : F[X]).natDegree ≤ 2 := natDegree_X_pow_le 2
      have dA := N₁.A_natDegree; have dB := N₁.B_natDegree
      have h1 : (u * N₁.B).natDegree ≤ 6 := (natDegree_mul_le_of_le du dB).trans (by omega)
      have h2 : G.natDegree ≤ 4 := natDegree_add_le_of_degree_le ((dg 1).trans (by omega))
        ((natDegree_mul_le_of_le dX2 (dg 0)).trans (by omega))
      have h3 : (G * N₁.A).natDegree ≤ 6 := (natDegree_mul_le_of_le h2 dA).trans (by omega)
      have h5 : (N₁.A * (u * N₁.B + G * N₁.A)).natDegree ≤ 8 :=
        (natDegree_mul_le_of_le dA (natDegree_add_le_of_degree_le h1 h3)).trans (by omega)
      have h6 : (C δ * N₁.B ^ 2).natDegree ≤ 8 :=
        (natDegree_C_mul_le _ _).trans ((natDegree_pow_le_of_le 2 dB).trans (by omega))
      have := natDegree_add_le_of_degree_le h5 h6
      omega
  have hδ0 : δ = 0 := by
    have := congrArg (fun p => Polynomial.eval z p) hP2
    simp only [eval_add, eval_mul, hAz, zero_mul, zero_add, eval_C, eval_pow, eval_zero] at this
    exact (mul_eq_zero.mp this).resolve_right (pow_ne_zero 2 hBz)
  have hW : u * N₁.B + G * N₁.A = 0 := by
    rw [hδ0, map_zero, zero_mul, add_zero] at hP2
    exact (mul_eq_zero.mp hP2).resolve_left hA₁ne
  have hμ1 : μ = 1 := by
    have hv := congrArg (fun p => Polynomial.eval z p) hW
    have hd := congrArg (fun p => Polynomial.eval z (derivative p)) hW
    simp only [derivative_add, derivative_mul, N₁.derivative_A, hu, derivative_C,
      derivative_X, derivative_X_sq_charTwo, eval_add, eval_mul, eval_C, eval_X, eval_pow,
      eval_zero, hAz, derivative_zero, zero_mul, mul_zero, add_zero, zero_add, mul_one] at hv hd
    have hu0' : (N₂.α 1 - μ * N₁.α 1 + (N₂.α 0 - μ * N₁.α 0) * z ^ 2 + (1 + μ) * z) *
        N₁.B.eval z = 0 := by linear_combination hv
    have hu0 := (mul_eq_zero.mp hu0').resolve_right hBz
    have : (1 + μ) * N₁.B.eval z = 0 := by
      linear_combination (norm := char2_ring) hd + (derivative N₁.B).eval z * hu0
    have := (mul_eq_zero.mp this).resolve_right hBz
    linear_combination (norm := char2_ring) this
  -- conclusion
  have hp₁ := N₁.node_point t (hc t)
  have hp₂ := N₂.node_point t (hc₂ t)
  have e₁ : N₁.L (N₁.w t) 3 = N₁.w t 2 * (N₁.na t * N₁.α 3 + (N₁.fp 3).eval (N₁.nx t)) := by
    conv_lhs => rw [hp₁]
    rw [map_smul, Pi.smul_apply, smul_eq_mul, N₁.L_point]
  have e₂ : N₂.L (N₂.w t) 3 = N₂.w t 2 * (N₂.na t * N₂.α 3 + (N₂.fp 3).eval (N₂.nx t)) := by
    conv_lhs => rw [hp₂]
    rw [map_smul, Pi.smul_apply, smul_eq_mul, N₂.L_point]
  rw [e₁, e₂, hT t, hδ0, hμ1, hw]; ring

end ConeNodes

end OctonionRank
