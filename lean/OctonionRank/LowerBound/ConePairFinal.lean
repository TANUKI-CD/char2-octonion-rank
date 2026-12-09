import OctonionRank.LowerBound.ConePairNode

/-! The final polynomial contradiction for two paired cone sides. In a ruling chart of the
first side, the orientation scalar `r` of each node satisfies `r² + r = S T` and a linear
equation `Q₀(ξ) r = h(ξ) T a + j(ξ)` obtained from the mixed block of the paired dyad.
Eliminating `r` with the second splitting equation gives a polynomial of degree at most nine
vanishing at the ten nodes; its derivative at the double root of `A` is a nonzero multiple of
`det`, a contradiction. -/

namespace OctonionRank

open Module Matrix RegularSide Polynomial

variable {F : Type*} [Field F]

theorem derivative_sq_charTwo [CharP F 2] (p : F[X]) : derivative (p ^ 2) = 0 := by
  rw [derivative_sq, show (2 : F) = 0 from CharTwo.two_eq_zero, map_zero, zero_mul, zero_mul]

theorem derivative_X_sq_charTwo [CharP F 2] : derivative (X ^ 2 : F[X]) = 0 := by
  rw [derivative_X_sq, show (2 : F) = 0 from CharTwo.two_eq_zero, map_zero, zero_mul]

/-- Elimination of the orientation scalar. -/
theorem elim_key [CharP F 2] {A ξ a T S L1 j h Q r W : F} (hr : r ^ 2 + r = S * T)
    (h2 : Q * r = T * a * h + j) (hT : T * a ^ 2 = L1 + ξ ^ 2 * S + a * ξ)
    (hW : ξ ^ 2 * h ^ 2 + Q ^ 2 = W) :
    A ^ 2 * (h ^ 2 * T * (L1 + ξ * a) + S * T * W + j ^ 2 + Q * h * T * a + Q * j) = 0 := by
  rw [← hW]
  linear_combination (norm := char2_ring) A ^ 2 * ((Q * r + T * a * h + j + Q) * h2 +
    Q ^ 2 * hr + h ^ 2 * T * hT)

namespace ConeNodes

variable (N : ConeNodes F)

/-- A linear form on the cone coordinates evaluated along the chart quartic, cleared by `A`. -/
noncomputable def chartPoly (k : (Fin 4 → F) →ₗ[F] F) : F[X] :=
  C (k (Pi.single 0 1)) * N.B + C (k (Pi.single 1 1)) * (X * N.A) + C (k (Pi.single 2 1)) * N.A +
    C (k (Pi.single 3 1)) * (X ^ 2 * N.A)

theorem chartPoly_natDegree (k : (Fin 4 → F) →ₗ[F] F) : (N.chartPoly k).natDegree ≤ 4 := by
  have hA := N.A_natDegree; have hB := N.B_natDegree
  have h1 : (X * N.A).natDegree ≤ 3 :=
    (natDegree_mul_le_of_le natDegree_X_le hA).trans (by omega)
  have h2 : (X ^ 2 * N.A).natDegree ≤ 4 :=
    (natDegree_mul_le_of_le (natDegree_pow_le_of_le 2 natDegree_X_le) hA).trans (by omega)
  unfold chartPoly
  refine natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
    (natDegree_add_le_of_degree_le ?_ ?_) ?_) ?_
  · exact (natDegree_C_mul_le _ _).trans hB
  · exact (natDegree_C_mul_le _ _).trans (h1.trans (by omega))
  · exact (natDegree_C_mul_le _ _).trans (hA.trans (by omega))
  · exact (natDegree_C_mul_le _ _).trans h2

theorem point_decomp (a x : F) : (![a, x, 1, x ^ 2] : Fin 4 → F) =
    a • Pi.single 0 1 + x • Pi.single 1 1 + Pi.single 2 1 + x ^ 2 • Pi.single 3 1 := by
  funext i; fin_cases i <;> simp

theorem chartPoly_eval (k : (Fin 4 → F) →ₗ[F] F) {a x : F}
    (hB : N.B.eval x = N.A.eval x * a) :
    (N.chartPoly k).eval x = N.A.eval x * k ![a, x, 1, x ^ 2] := by
  rw [point_decomp]
  simp only [chartPoly, eval_add, eval_mul, eval_C, eval_X, eval_pow, hB, map_add, map_smul,
    smul_eq_mul]
  ring

theorem Cc_eq_cone [CharP F 2] : N.Cc = C (N.α 3) * N.B + N.A * N.fp 3 := by
  unfold Cc B A
  char2_ring

theorem derivative_A [CharP F 2] : derivative N.A = 0 := by
  unfold A
  rw [derivative_add, derivative_C, derivative_C_mul, derivative_X_sq_charTwo]
  simp

/-- The final contradiction. -/
theorem cone_pair_final [CharP F 2] [IsAlgClosed F]
    (hα3 : N.α 3 ≠ 0) (hc : ∀ t, N.w t 2 ≠ 0) (hinj : Function.Injective N.nx)
    (hAB : ∀ z, N.A.eval z = 0 → N.B.eval z ≠ 0)
    (c y02 y03 y12 y13 e0 e1 e0' e1' : F) (hdet : c * (y02 * y13 + y03 * y12) = 1)
    (k0 k1 k0' k1' : (Fin 4 → F) →ₗ[F] F)
    (hnode : ∀ t, ∃ r : F,
      r ^ 2 + r = (N.na t * N.α 0 + (N.fp 0).eval (N.nx t)) *
        (N.na t * N.α 3 + (N.fp 3).eval (N.nx t)) ∧
      c * (N.nx t * (y02 + N.nx t * y03) + y12 + N.nx t * y13) * r =
        (N.na t * N.α 3 + (N.fp 3).eval (N.nx t)) * N.na t * (c * (N.nx t * y03 + y13)) +
        (c * N.nx t * (N.na t * N.α 3 + (N.fp 3).eval (N.nx t)) * (N.nx t * e0 + e1) +
          N.nx t * k0 ![N.na t, N.nx t, 1, N.nx t ^ 2] + k1 ![N.na t, N.nx t, 1, N.nx t ^ 2]) ∧
      N.nx t * (c * N.nx t * (N.na t * N.α 3 + (N.fp 3).eval (N.nx t)) * (N.nx t * e0 + e1) +
          N.nx t * k0 ![N.na t, N.nx t, 1, N.nx t ^ 2] + k1 ![N.na t, N.nx t, 1, N.nx t ^ 2]) +
        c * (c * N.nx t * (N.na t * N.α 3 + (N.fp 3).eval (N.nx t)) * (N.nx t * e0' + e1') +
          N.nx t * k0' ![N.na t, N.nx t, 1, N.nx t ^ 2] +
          k1' ![N.na t, N.nx t, 1, N.nx t ^ 2]) = 0) :
    False := by
  classical
  -- polynomials
  set hP : F[X] := C c * (X * C y03 + C y13) with hhP
  set qP : F[X] := C c * (X * (C y02 + X * C y03) + C y12 + X * C y13) with hqP
  set jP : F[X] := C c * X * N.Cc * (C e0 * X + C e1) + X * N.chartPoly k0 + N.chartPoly k1
    with hjP
  set rP : F[X] := C c * X * N.Cc * (C e0' * X + C e1') + X * N.chartPoly k0' + N.chartPoly k1'
    with hrP
  set W2 : F[X] := (C c * (C y02 * X + C y12)) ^ 2 with hW2
  set EP : F[X] := hP ^ 2 * N.Cc * (N.Nj 1 + X * N.B) + N.Nj 0 * N.Cc * W2 + jP ^ 2 +
    qP * hP * N.Cc * N.B + qP * jP * N.A with hEP
  -- node evaluations
  have hB : ∀ t, N.B.eval (N.nx t) = N.A.eval (N.nx t) * N.na t := by
    intro t; linear_combination (norm := char2_ring) N.node_eq1 t (hc t)
  have hCc : ∀ t, N.Cc.eval (N.nx t) =
      N.A.eval (N.nx t) * (N.na t * N.α 3 + (N.fp 3).eval (N.nx t)) := by
    intro t; rw [Cc_eq_cone]; simp only [eval_add, eval_mul, eval_C, hB t]; ring
  have hN : ∀ j t, (N.Nj j).eval (N.nx t) =
      N.A.eval (N.nx t) * (N.na t * N.α j + (N.fp j).eval (N.nx t)) := by
    intro j t; simp only [Nj, eval_add, eval_mul, eval_C, hB t]; ring
  -- degrees
  have dA := N.A_natDegree; have dB := N.B_natDegree; have dCc := N.Cc_natDegree
  have dN := N.Nj_natDegree
  have dX : (X : F[X]).natDegree ≤ 1 := natDegree_X_le
  have dk := N.chartPoly_natDegree
  have dlin : ∀ u v : F, (C u * X + C v : F[X]).natDegree ≤ 1 := fun u v =>
    natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans dX)
      ((natDegree_C v).le.trans (by omega))
  have dCX : ∀ u v : F, (C c * X * N.Cc * (C u * X + C v)).natDegree ≤ 4 := fun u v =>
    (natDegree_mul_le_of_le (natDegree_mul_le_of_le ((natDegree_C_mul_le _ _).trans dX) dCc)
      (dlin u v)).trans (by omega)
  have djP0 : jP.natDegree ≤ 5 :=
    natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le ((dCX e0 e1).trans (by omega))
      ((natDegree_mul_le_of_le dX (dk k0)).trans (by omega))) ((dk k1).trans (by omega))
  have drP : rP.natDegree ≤ 5 :=
    natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le ((dCX e0' e1').trans (by omega))
      ((natDegree_mul_le_of_le dX (dk k0')).trans (by omega))) ((dk k1').trans (by omega))
  -- first identity: X jP = c rP
  have hP1 : X * jP + C c * rP = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hinj
    · intro t
      obtain ⟨r, -, -, h1⟩ := hnode t
      simp only [hjP, hrP, eval_add, eval_mul, eval_C, eval_X, N.chartPoly_eval _ (hB t), hCc t]
      linear_combination (norm := ring_nf) N.A.eval (N.nx t) * h1
    · simp only [Fintype.card_fin]
      have : (X * jP + C c * rP).natDegree ≤ 6 :=
        natDegree_add_le_of_degree_le ((natDegree_mul_le_of_le dX djP0).trans (by omega))
          ((natDegree_C_mul_le _ _).trans (drP.trans (by omega)))
      omega
  have djP : jP.natDegree ≤ 4 := by
    have hXj : X * jP = C c * rP := by linear_combination (norm := char2_ring) hP1
    by_cases hj : jP = 0
    · rw [hj]; simp
    · have h1 : (X * jP).natDegree = jP.natDegree + 1 := by
        rw [natDegree_mul X_ne_zero hj, natDegree_X]; ring
      have h2 : (C c * rP).natDegree ≤ 5 := (natDegree_C_mul_le _ _).trans drP
      rw [hXj] at h1
      omega
  -- the eliminated identity vanishes at the nodes
  have hE : EP = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hinj
    · intro t
      obtain ⟨r, hr, h2, -⟩ := hnode t
      have hn2 := N.node_eq2 t (hc t)
      have hT : (N.na t * N.α 3 + (N.fp 3).eval (N.nx t)) * N.na t ^ 2 =
          (N.na t * N.α 1 + (N.fp 1).eval (N.nx t)) +
            N.nx t ^ 2 * (N.na t * N.α 0 + (N.fp 0).eval (N.nx t)) + N.na t * N.nx t := by
        linear_combination (norm := char2_ring) hn2
      have key := elim_key (A := N.A.eval (N.nx t)) (W := (c * (y02 * N.nx t + y12)) ^ 2)
        hr h2 hT (by char2_ring)
      simp only [hEP, hhP, hqP, hjP, hW2, eval_add, eval_mul, eval_pow, eval_C, eval_X,
        N.chartPoly_eval _ (hB t), hCc t, hN, hB t]
      linear_combination key
    · simp only [Fintype.card_fin]
      have dh : hP.natDegree ≤ 1 :=
        (natDegree_C_mul_le _ _).trans (natDegree_add_le_of_degree_le
          ((natDegree_mul_le_of_le dX (natDegree_C _).le).trans (by omega))
          ((natDegree_C _).le.trans (by omega)))
      have dq : qP.natDegree ≤ 2 := by
        have : (X * (C y02 + X * C y03) + C y12 + X * C y13 : F[X]).natDegree ≤ 2 := by
          compute_degree
        exact (natDegree_C_mul_le _ _).trans this
      have dW : W2.natDegree ≤ 2 :=
        natDegree_pow_le_of_le 2 ((natDegree_C_mul_le _ _).trans (dlin _ _)) |>.trans (by omega)
      have t1 : (hP ^ 2 * N.Cc * (N.Nj 1 + X * N.B)).natDegree ≤ 9 :=
        (natDegree_mul_le_of_le (natDegree_mul_le_of_le (natDegree_pow_le_of_le 2 dh) dCc)
          (natDegree_add_le_of_degree_le ((dN 1).trans (by omega))
            (natDegree_mul_le_of_le dX dB))).trans (by omega)
      have t2 : (N.Nj 0 * N.Cc * W2).natDegree ≤ 9 :=
        (natDegree_mul_le_of_le (natDegree_mul_le_of_le (dN 0) dCc) dW).trans (by omega)
      have t3 : (jP ^ 2).natDegree ≤ 9 := (natDegree_pow_le_of_le 2 djP).trans (by omega)
      have t4 : (qP * hP * N.Cc * N.B).natDegree ≤ 9 :=
        (natDegree_mul_le_of_le (natDegree_mul_le_of_le (natDegree_mul_le_of_le dq dh) dCc)
          dB).trans (by omega)
      have t5 : (qP * jP * N.A).natDegree ≤ 9 :=
        (natDegree_mul_le_of_le (natDegree_mul_le_of_le dq djP) dA).trans (by omega)
      have : EP.natDegree ≤ 9 :=
        natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
          (natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le t1 t2) t3) t4) t5
      omega
  -- the derivative at the double root of A
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (N.α 2 / N.α 3) (by norm_num : 0 < 2)
  have hAz : N.A.eval z = 0 := by
    simp only [A, eval_add, eval_C, eval_mul, eval_pow, eval_X, hz]
    field_simp
    char2_ring
  set U : F[X] := hP ^ 2 * C (N.α 3) * N.B * N.fp 1 +
    hP ^ 2 * N.fp 3 * (C (N.α 1) * N.B + N.A * N.fp 1 + X * N.B) +
    (C (N.α 0) * N.B * N.fp 3 + C (N.α 3) * N.B * N.fp 0 + N.A * N.fp 0 * N.fp 3) * W2 +
    qP * hP * N.fp 3 * N.B + qP * jP with hU
  set M : F[X] := C (N.α 1) * hP ^ 2 + C (N.α 0) * W2 +
    (C c) ^ 2 * (C y02 * C y03 * X ^ 2 + C y12 * C y13) +
    (C c) ^ 2 * (C y02 * C y13 + C y03 * C y12) * X with hM
  have hdec : EP = N.A * U + C (N.α 3) * N.B ^ 2 * M + jP ^ 2 := by
    rw [hEP, hU, hM, Cc_eq_cone, Nj, Nj]
    simp only [hhP, hqP, hW2]
    char2_ring
  have hM' : derivative M = (C c) ^ 2 * (C y02 * C y13 + C y03 * C y12) := by
    rw [hM, hW2]
    simp only [derivative_add, derivative_mul, derivative_C, derivative_sq_charTwo, derivative_X, zero_mul, mul_zero, zero_add, add_zero, mul_one]
  have hd : (derivative EP).eval z = N.α 3 * N.B.eval z ^ 2 * (c ^ 2 * (y02 * y13 + y03 * y12)) := by
    rw [hdec]
    simp only [derivative_add, derivative_mul, derivative_sq_charTwo, N.derivative_A, hM',
      derivative_C, eval_add, eval_mul, eval_C, eval_pow, hAz, zero_mul, mul_zero,
      zero_add, add_zero]
  rw [hE, derivative_zero, eval_zero] at hd
  have hcz : c ≠ 0 := by rintro rfl; simp at hdet
  have : N.α 3 * N.B.eval z ^ 2 * c = 0 := by
    linear_combination (norm := char2_ring) hd + N.α 3 * N.B.eval z ^ 2 * c * hdet
  rcases mul_eq_zero.mp this with h | h
  · rcases mul_eq_zero.mp h with h | h
    · exact hα3 h
    · exact hAB z hAz (pow_eq_zero_iff (by norm_num) |>.mp h)
  · exact hcz h

end ConeNodes

end OctonionRank
