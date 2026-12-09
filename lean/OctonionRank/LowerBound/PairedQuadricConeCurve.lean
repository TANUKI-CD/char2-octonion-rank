import OctonionRank.LowerBound.PairedQuadricCurveCross
import OctonionRank.LowerBound.PairedQuadricConeChart

/-! The nodes of a cone side in a ruling chart as a `NodeCurve`: a functional `ℓ` takes the value
`κₜ · (ℓ₀ B + ℓ₁ X A + ℓ₂ A + ℓ₃ X² A)(xₜ)` at the node `t`, with `κₜ = cₜ / A(xₜ)`. -/

namespace OctonionRank

open Module Matrix Polynomial Finset

variable {F : Type*} [Field F]

namespace ConeNodes

variable (N : ConeNodes F)

/-- The curve polynomial with coefficient vector `c`. -/
noncomputable def pol (c : Fin 4 → F) : F[X] :=
  C (c 0) * N.B + N.A * (C (c 1) * X + C (c 2) + C (c 3) * X ^ 2)

/-- The curve polynomial of a functional. -/
noncomputable def onC (ℓ : (Fin 4 → F) →ₗ[F] F) : F[X] := N.pol fun j => ℓ (Pi.single j 1)

theorem pol_natDegree (c : Fin 4 → F) : (N.pol c).natDegree ≤ 4 := by
  have hB := N.B_natDegree; have hA := N.A_natDegree
  unfold pol
  refine (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans hB)
    (natDegree_mul_le.trans ?_))
  have : (C (c 1) * X + C (c 2) + C (c 3) * X ^ 2 : F[X]).natDegree ≤ 2 := by compute_degree
  omega

theorem functional_point (ℓ : (Fin 4 → F) →ₗ[F] F) (a x : F) :
    ℓ ![a, x, 1, x ^ 2] = a * ℓ (Pi.single 0 1) + x * ℓ (Pi.single 1 1) + ℓ (Pi.single 2 1) +
      x ^ 2 * ℓ (Pi.single 3 1) := by
  have : (![a, x, 1, x ^ 2] : Fin 4 → F) = a • Pi.single 0 1 + x • Pi.single 1 1 +
      Pi.single 2 1 + x ^ 2 • Pi.single 3 1 := by
    funext i; fin_cases i <;> simp [Pi.single_apply]
  rw [this]
  simp

theorem onC_node [CharP F 2] (t : Fin 10) (hc : N.w t 2 ≠ 0) (hA : N.A.eval (N.nx t) ≠ 0)
    (ℓ : (Fin 4 → F) →ₗ[F] F) :
    ℓ (N.w t) = N.w t 2 / N.A.eval (N.nx t) * (N.onC ℓ).eval (N.nx t) := by
  have h1 := N.node_eq1 t hc
  conv_lhs => rw [N.node_point t hc, map_smul, functional_point]
  simp only [onC, pol, eval_add, eval_mul, eval_C, eval_X, eval_pow, smul_eq_mul]
  rw [div_mul_eq_mul_div, eq_div_iff hA]
  linear_combination (norm := char2_ring) (N.w t 2 * ℓ (Pi.single 0 1)) * h1

/-- The node curve of a cone side in a chart. -/
noncomputable def curve [CharP F 2] (hc : ∀ t, N.w t 2 ≠ 0) (hinj : Function.Injective N.nx)
    (hA : ∀ t, N.A.eval (N.nx t) ≠ 0) : NodeCurve F (Fin 4 → F) where
  w := N.w
  x := N.nx
  κ t := N.w t 2 / N.A.eval (N.nx t)
  onC := N.onC
  inj := hinj
  κ_ne t := div_ne_zero (hc t) (hA t)
  deg _ := N.pol_natDegree _
  node ℓ t := N.onC_node t (hc t) (hA t) ℓ

theorem sum_onC (r : Fin 3 → F) (Λ : (Fin 4 → F) →ₗ[F] (Fin 3 → F)) :
    ∑ l, C (r l) * N.onC (coordLin Λ l) = N.pol fun j => ∑ l, r l * Λ (Pi.single j 1) l := by
  simp only [onC, pol, coordLin, LinearMap.comp_apply, LinearMap.proj_apply, Fin.sum_univ_three,
    C_add, C_mul]
  ring

theorem onC_coordLin (Λ : (Fin 4 → F) →ₗ[F] (Fin 3 → F)) (k : Fin 3) :
    N.onC (coordLin Λ k) = N.pol fun j => Λ (Pi.single j 1) k := rfl

/-- The cleared splitting polynomial is a nonzero multiple of the node polynomial. -/
theorem P10_eq_node [CharP F 2] (hc : ∀ t, N.w t 2 ≠ 0) (hinj : Function.Injective N.nx)
    (hA : ∀ t, N.A.eval (N.nx t) ≠ 0) (hP : N.P10 ≠ 0) :
    ∃ v : F, v ≠ 0 ∧ N.P10 = C v * (N.curve hc hinj hA).P := by
  obtain ⟨V, hV⟩ := exists_mul_nodePoly N.nx hinj N.P10 fun t => N.P10_node t (hc t) (hA t)
  have hVd : V.natDegree ≤ 0 := natDegree_quot_le hV (by simpa using N.P10_natDegree)
  refine ⟨V.coeff 0, ?_, ?_⟩
  · intro h0
    apply hP
    rw [hV, eq_C_of_natDegree_le_zero hVd, h0, C_0, mul_zero]
  · rw [hV, eq_C_of_natDegree_le_zero hVd, mul_comm]
    simp only [coeff_C_zero]
    rfl

end ConeNodes

end OctonionRank
