import OctonionRank.LowerBound.ConePairCongr

/-! Quadrics through the ten nodes of a cone side. In a ruling chart, a quadric vanishing at
the nodes vanishes identically on the quartic `x ↦ (B, xA, A, x²A)` (degree eight, ten roots).
Hence it vanishes at the vertex `e₀` (the point `x = z` of the quartic, where `A(z) = 0`), and
it lies in the pencil spanned by the cone `b² + cd` and the first splitting quadric
`c L₂ + d L₃` (`regular_pencil_paired_quadrics`, section on the quadric cone). -/

namespace OctonionRank

open Module Matrix RegularSide Polynomial

variable {F : Type*} [Field F]

theorem vec4_decomp (u : Fin 4 → F) : u = u 0 • Pi.single 0 1 + u 1 • Pi.single 1 1 +
    u 2 • Pi.single 2 1 + u 3 • Pi.single 3 1 := by
  funext i; fin_cases i <;> simp

/-- Coordinate expansion of a bilinear form. -/
theorem bilin_expand (β : (Fin 4 → F) →ₗ[F] (Fin 4 → F) →ₗ[F] F) (u v : Fin 4 → F) :
    β u v = ∑ i, ∑ j, u i * v j * β (Pi.single i 1) (Pi.single j 1) := by
  conv_lhs => rw [vec4_decomp u, vec4_decomp v]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    Fin.sum_univ_four]
  ring

namespace ConeNodes

variable (N : ConeNodes F)

local notation "e" i => (Pi.single i (1 : F) : Fin 4 → F)

/-- A quadric along the chart quartic. -/
noncomputable def qpol (β : (Fin 4 → F) →ₗ[F] (Fin 4 → F) →ₗ[F] F) : F[X] :=
  C (β (e 0) (e 0)) * N.B ^ 2 + N.B * N.A * (C (β (e 0) (e 1) + β (e 1) (e 0)) * X +
    C (β (e 0) (e 2) + β (e 2) (e 0)) + C (β (e 0) (e 3) + β (e 3) (e 0)) * X ^ 2) +
  N.A ^ 2 * (C (β (e 1) (e 1)) * X ^ 2 + C (β (e 1) (e 2) + β (e 2) (e 1)) * X +
    C (β (e 1) (e 3) + β (e 3) (e 1)) * X ^ 3 + C (β (e 2) (e 2)) +
    C (β (e 2) (e 3) + β (e 3) (e 2)) * X ^ 2 + C (β (e 3) (e 3)) * X ^ 4)

theorem qpol_eval (β : (Fin 4 → F) →ₗ[F] (Fin 4 → F) →ₗ[F] F) (x : F) :
    (N.qpol β).eval x = β ![N.B.eval x, x * N.A.eval x, N.A.eval x, x ^ 2 * N.A.eval x]
      ![N.B.eval x, x * N.A.eval x, N.A.eval x, x ^ 2 * N.A.eval x] := by
  rw [bilin_expand]
  simp only [qpol, eval_add, eval_mul, eval_pow, eval_C, eval_X, Fin.sum_univ_four,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  ring

theorem qpol_natDegree (β : (Fin 4 → F) →ₗ[F] (Fin 4 → F) →ₗ[F] F) :
    (N.qpol β).natDegree ≤ 8 := by
  have dA := N.A_natDegree; have dB := N.B_natDegree
  have g2 : (C (β (e 0) (e 1) + β (e 1) (e 0)) * X + C (β (e 0) (e 2) + β (e 2) (e 0)) +
      C (β (e 0) (e 3) + β (e 3) (e 0)) * X ^ 2 : F[X]).natDegree ≤ 2 := by compute_degree
  have g4 : (C (β (e 1) (e 1)) * X ^ 2 + C (β (e 1) (e 2) + β (e 2) (e 1)) * X +
      C (β (e 1) (e 3) + β (e 3) (e 1)) * X ^ 3 + C (β (e 2) (e 2)) +
      C (β (e 2) (e 3) + β (e 3) (e 2)) * X ^ 2 + C (β (e 3) (e 3)) * X ^ 4 : F[X]).natDegree ≤ 4 := by
    compute_degree
  unfold qpol
  refine natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le ?_ ?_) ?_
  · exact (natDegree_C_mul_le _ _).trans ((natDegree_pow_le_of_le 2 dB).trans (by omega))
  · exact (natDegree_mul_le_of_le (natDegree_mul_le_of_le dB dA) g2).trans (by omega)
  · exact (natDegree_mul_le_of_le (natDegree_pow_le_of_le 2 dA) g4).trans (by omega)

/-- A quadric through the nodes vanishes identically along the chart quartic. -/
theorem qpol_eq_zero [CharP F 2] (hc : ∀ t, N.w t 2 ≠ 0) (hinj : Function.Injective N.nx)
    (β : (Fin 4 → F) →ₗ[F] (Fin 4 → F) →ₗ[F] F) (hβ : ∀ t, β (N.w t) (N.w t) = 0) :
    N.qpol β = 0 := by
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hinj
  · intro t
    rw [qpol_eval]
    have hB : N.B.eval (N.nx t) = N.A.eval (N.nx t) * N.na t := by
      linear_combination (norm := char2_ring) N.node_eq1 t (hc t)
    have hv : (![N.B.eval (N.nx t), N.nx t * N.A.eval (N.nx t), N.A.eval (N.nx t),
        N.nx t ^ 2 * N.A.eval (N.nx t)] : Fin 4 → F) =
        N.A.eval (N.nx t) • ![N.na t, N.nx t, 1, N.nx t ^ 2] := by
      funext i; fin_cases i <;> simp [hB] <;> ring
    have hVV : β ![N.na t, N.nx t, 1, N.nx t ^ 2] ![N.na t, N.nx t, 1, N.nx t ^ 2] = 0 := by
      have h := hβ t
      rw [N.node_point t (hc t), LinearMap.map_smul₂, map_smul, smul_smul, smul_eq_mul] at h
      exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (hc t) (hc t))
    rw [hv, LinearMap.map_smul₂, map_smul, hVV, smul_zero, smul_zero]
  · have := N.qpol_natDegree β
    simp only [Fintype.card_fin]; omega

theorem exists_A_root [IsAlgClosed F] [CharP F 2] (hα3 : N.α 3 ≠ 0) :
    ∃ z, N.α 3 * z ^ 2 = N.α 2 ∧ N.A.eval z = 0 := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (N.α 2 / N.α 3) (by norm_num : 0 < 2)
  have hz' : N.α 3 * z ^ 2 = N.α 2 := by rw [hz]; field_simp
  refine ⟨z, hz', ?_⟩
  simp only [A, eval_add, eval_C, eval_mul, eval_pow, eval_X]
  linear_combination (norm := char2_ring) hz'

/-- In a chart, a quadric through the nodes vanishes at the vertex. -/
theorem vertex_of_chart [CharP F 2] [IsAlgClosed F] (hα3 : N.α 3 ≠ 0) (hc : ∀ t, N.w t 2 ≠ 0)
    (hinj : Function.Injective N.nx) (hAB : ∀ z, N.A.eval z = 0 → N.B.eval z ≠ 0)
    (β : (Fin 4 → F) →ₗ[F] (Fin 4 → F) →ₗ[F] F) (hβ : ∀ t, β (N.w t) (N.w t) = 0) :
    β (e 0) (e 0) = 0 := by
  obtain ⟨z, -, hz⟩ := N.exists_A_root hα3
  have h := congrArg (fun p => Polynomial.eval z p) (N.qpol_eq_zero hc hinj β hβ)
  simp only [qpol_eval, hz, mul_zero, eval_zero] at h
  have hv : (![N.B.eval z, 0, 0, 0] : Fin 4 → F) = N.B.eval z • e 0 := by
    funext i; fin_cases i <;> simp
  rw [hv, LinearMap.map_smul₂, map_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc] at h
  rcases mul_eq_zero.mp h with h | h
  · exact absurd (mul_self_eq_zero.mp h) (hAB z hz)
  · exact h

/-- Any cone side: a quadric through the nodes vanishes at the vertex. -/
theorem vertex_of_nodes [CharP F 2] [IsAlgClosed F]
    (β : (Fin 4 → F) →ₗ[F] (Fin 4 → F) →ₗ[F] F) (hβ : ∀ t, β (N.w t) (N.w t) = 0) :
    β (e 0) (e 0) = 0 := by
  obtain ⟨γ, hα3, hc, hinj, -, hAB, -⟩ := N.exists_chart_graph
  let β' := β.compl₁₂ (chartInv γ) (chartInv γ)
  have h := (N.transform γ).vertex_of_chart hα3 hc hinj hAB β' (fun t => by
    show β (chartInv γ (chartLin γ (N.w t))) (chartInv γ (chartLin γ (N.w t))) = 0
    rw [chartInv_chartLin]; exact hβ t)
  have he : chartInv γ (e 0) = e 0 := by
    funext i; fin_cases i <;> simp [chartInv]
  change β (chartInv γ (e 0)) (chartInv γ (e 0)) = 0 at h
  rwa [he] at h

/-- In a chart, a quadric through the nodes lies in the pencil of the cone and the first
splitting quadric. -/
theorem pencil_of_chart [CharP F 2] [IsAlgClosed F] (hα3 : N.α 3 ≠ 0) (hc : ∀ t, N.w t 2 ≠ 0)
    (hinj : Function.Injective N.nx) (hAB : ∀ z, N.A.eval z = 0 → N.B.eval z ≠ 0)
    (β : (Fin 4 → F) →ₗ[F] (Fin 4 → F) →ₗ[F] F) (hβ : ∀ t, β (N.w t) (N.w t) = 0) :
    ∃ l m : F, ∀ w, β w w = l * (w 1 ^ 2 + w 2 * w 3) + m * (w 2 * N.L w 2 + w 3 * N.L w 3) := by
  obtain ⟨z, hz', hz⟩ := N.exists_A_root hα3
  have hBz := hAB z hz
  have hq := N.qpol_eq_zero hc hinj β hβ
  -- the vertex coefficient
  have haa : β (e 0) (e 0) = 0 := N.vertex_of_chart hα3 hc hinj hAB β hβ
  set g2 : F[X] := C (β (e 0) (e 1) + β (e 1) (e 0)) * X + C (β (e 0) (e 2) + β (e 2) (e 0)) +
    C (β (e 0) (e 3) + β (e 3) (e 0)) * X ^ 2 with hg2
  set g4 : F[X] := C (β (e 1) (e 1)) * X ^ 2 + C (β (e 1) (e 2) + β (e 2) (e 1)) * X +
    C (β (e 1) (e 3) + β (e 3) (e 1)) * X ^ 3 + C (β (e 2) (e 2)) +
    C (β (e 2) (e 3) + β (e 3) (e 2)) * X ^ 2 + C (β (e 3) (e 3)) * X ^ 4 with hg4def
  have hA0 : N.A ≠ 0 := by
    intro h; apply hα3
    have := congrArg (fun p => p.coeff 2) h
    simpa [A, coeff_X_pow] using this
  have hG : N.B * g2 + N.A * g4 = 0 := by
    have : N.A * (N.B * g2 + N.A * g4) = 0 := by
      rw [← hq, qpol, haa, map_zero, zero_mul, zero_add]; ring
    exact (mul_eq_zero.mp this).resolve_left hA0
  have hv := congrArg (fun p => Polynomial.eval z p) hG
  have hd := congrArg (fun p => Polynomial.eval z (derivative p)) hG
  simp only [derivative_add, derivative_mul, N.derivative_A, eval_add, eval_mul, eval_zero, hz,
    derivative_zero, zero_mul, add_zero, zero_add] at hv hd
  have hg2z : g2.eval z = 0 := (mul_eq_zero.mp hv).resolve_left hBz
  rw [hg2z, mul_zero, zero_add] at hd
  have hg2d : (derivative g2).eval z = 0 := (mul_eq_zero.mp hd).resolve_left hBz
  have hab : β (e 0) (e 1) + β (e 1) (e 0) = 0 := by
    rw [hg2] at hg2d
    simp only [derivative_add, derivative_mul, derivative_C, derivative_X, derivative_X_sq_charTwo,
      zero_mul, zero_add, mul_one, mul_zero, add_zero, eval_C] at hg2d
    exact hg2d
  set μ := (β (e 0) (e 3) + β (e 3) (e 0)) / N.α 3 with hμ
  have had : β (e 0) (e 3) + β (e 3) (e 0) = μ * N.α 3 := by rw [hμ]; field_simp
  have hac : β (e 0) (e 2) + β (e 2) (e 0) = μ * N.α 2 := by
    rw [hg2] at hg2z
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow, hab, zero_mul, zero_add] at hg2z
    rw [had] at hg2z
    linear_combination (norm := char2_ring) hg2z - μ * hz'
  have hg2A : g2 = C μ * N.A := by
    rw [hg2, hab, hac, had]; simp only [A, map_zero, zero_mul, zero_add, C_mul]; ring
  have hg4 : g4 = C μ * N.B := by
    rw [hg2A] at hG
    have : N.A * (C μ * N.B + g4) = 0 := by linear_combination hG
    have := (mul_eq_zero.mp this).resolve_left hA0
    linear_combination (norm := char2_ring) this
  obtain ⟨b0, b1, b2, b3, b4⟩ := N.B_coeffs
  have hco := fun n => congrArg (fun p => p.coeff n) hg4
  have c0 := hco 0; have c1 := hco 1; have c2 := hco 2; have c3 := hco 3; have c4 := hco 4
  simp only [hg4def, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at c0 c1 c2 c3 c4
  simp only [b0, b1, b2, b3, b4] at c0 c1 c2 c3 c4
  norm_num at c0 c1 c2 c3 c4
  refine ⟨β (e 1) (e 1), μ, fun w => ?_⟩
  rw [bilin_expand]
  have hL : ∀ j, N.L w j = w 0 * N.α j + w 1 * N.L (e 1) j + w 2 * N.L (e 2) j +
      w 3 * N.L (e 3) j := by
    intro j
    conv_lhs => rw [vec4_decomp w]
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, α]
  rw [hL 2, hL 3]
  simp only [Fin.sum_univ_four]
  rw [haa] at *
  linear_combination (norm := char2_ring) w 0 * w 1 * hab + w 0 * w 2 * hac + w 0 * w 3 * had +
    w 2 ^ 2 * c0 + w 1 * w 2 * c1 + w 2 * w 3 * c2 + w 1 * w 3 * c3 + w 3 ^ 2 * c4

end ConeNodes

end OctonionRank
