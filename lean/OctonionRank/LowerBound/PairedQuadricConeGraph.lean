import OctonionRank.LowerBound.PairedQuadricConeSide

/-! The nodes of a cone side in a ruling chart: the ten nodes lie on the quartic
`x ↦ (B, xA, A, x²A)` with `A = α₂ + α₃ x²`, `B = f₂ + x² f₃`, have distinct ruling
parameters, and are the roots of the cleared second splitting equation `P₁₀`. -/

namespace OctonionRank

open Module Matrix Polynomial Finset Classical

variable {F : Type*} [Field F]

namespace ConeNodes

variable (N : ConeNodes F)

/-- Nodes in a subspace of small dimension contradict independence. -/
theorem card_le_of_mem_subspace (K : Submodule F (Fin 4 → F)) (m : ℕ)
    (hK : finrank F K ≤ m) (hm : m < 4) (S : Finset (Fin 10)) (hS : ∀ t ∈ S, N.w t ∈ K) :
    S.card ≤ m := by
  by_contra hlt
  push Not at hlt
  obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq (show m + 1 ≤ S.card by omega)
  let g : T → K := fun t => ⟨N.w t, hS t (hT t.2)⟩
  have hnot : ¬ LinearIndependent F g := by
    intro hli
    have := hli.fintype_card_le_finrank
    rw [Fintype.card_coe] at this
    omega
  obtain ⟨c, hc, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hnot
  let c' : Fin 10 → F := fun t => if h : t ∈ T then c ⟨t, h⟩ else 0
  have hsum : ∑ t ∈ T, c' t • N.w t = 0 := by
    have := congrArg Subtype.val hc
    simp only [Submodule.coe_sum, Submodule.coe_smul, g, Submodule.coe_zero] at this
    rw [← this, ← Finset.sum_attach T]
    apply Finset.sum_congr rfl
    intro t _
    simp [c', t.2]
  have := N.indep T (by omega) c' hsum i i.2
  simp [c'] at this
  exact hi this

/-- The coefficient of the vertex direction. -/
def α (j : Fin 4) : F := N.L (Pi.single 0 1) j

/-- The ruling part of the diagonal map along `(0, x, 1, x²)`. -/
noncomputable def fp (j : Fin 4) : F[X] :=
  C (N.L (Pi.single 2 1) j) + C (N.L (Pi.single 1 1) j) * X + C (N.L (Pi.single 3 1) j) * X ^ 2

noncomputable def A : F[X] := C (N.α 2) + C (N.α 3) * X ^ 2
noncomputable def B : F[X] := N.fp 2 + X ^ 2 * N.fp 3
noncomputable def Cc : F[X] := C (N.α 3) * N.fp 2 + C (N.α 2) * N.fp 3
noncomputable def Nj (j : Fin 4) : F[X] := C (N.α j) * N.B + N.A * N.fp j
/-- The cleared second splitting equation. -/
noncomputable def P10 : F[X] :=
  N.A ^ 2 * N.Nj 1 + X * N.B * N.A ^ 2 + X ^ 2 * N.A ^ 2 * N.Nj 0 + N.B ^ 2 * N.Cc

theorem L_point (a x : F) (j : Fin 4) :
    N.L ![a, x, 1, x ^ 2] j = a * N.α j + (N.fp j).eval x := by
  have : (![a, x, 1, x ^ 2] : Fin 4 → F) = a • Pi.single 0 1 + x • Pi.single 1 1 +
      Pi.single 2 1 + x ^ 2 • Pi.single 3 1 := by
    funext i; fin_cases i <;> simp [Pi.single_apply]
  rw [this]
  simp [α, fp]
  ring

/-- Affine coordinates of a chart node. -/
noncomputable def nx (t : Fin 10) : F := N.w t 1 / N.w t 2
noncomputable def na (t : Fin 10) : F := N.w t 0 / N.w t 2

theorem node_point (t : Fin 10) (hc : N.w t 2 ≠ 0) :
    N.w t = N.w t 2 • ![N.na t, N.nx t, 1, N.nx t ^ 2] := by
  have hp := N.pf t
  funext i; fin_cases i <;> simp [na, nx] <;> field_simp
  linear_combination -hp

theorem node_eq1 [CharP F 2] (t : Fin 10) (hc : N.w t 2 ≠ 0) :
    N.A.eval (N.nx t) * N.na t + N.B.eval (N.nx t) = 0 := by
  have h := N.N1 t
  rw [N.node_point t hc, map_smul] at h
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.tail_cons, Matrix.head_cons, L_point] at h
  have : N.w t 2 ^ 2 * (N.A.eval (N.nx t) * N.na t + N.B.eval (N.nx t)) = 0 := by
    simp only [A, B, eval_add, eval_mul, eval_C, eval_pow, eval_X]
    linear_combination h
  exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hc)

theorem node_eq2 [CharP F 2] (t : Fin 10) (hc : N.w t 2 ≠ 0) :
    (N.na t * N.α 1 + (N.fp 1).eval (N.nx t)) + N.nx t ^ 2 * (N.na t * N.α 0 + (N.fp 0).eval (N.nx t)) +
      N.na t ^ 2 * (N.na t * N.α 3 + (N.fp 3).eval (N.nx t)) + N.na t * N.nx t = 0 := by
  have h := N.N2 t
  rw [N.node_point t hc, map_smul] at h
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_zero, Matrix.cons_val_one, L_point] at h
  have : N.w t 2 ^ 3 * ((N.na t * N.α 1 + (N.fp 1).eval (N.nx t)) +
      N.nx t ^ 2 * (N.na t * N.α 0 + (N.fp 0).eval (N.nx t)) +
      N.na t ^ 2 * (N.na t * N.α 3 + (N.fp 3).eval (N.nx t)) + N.na t * N.nx t) = 0 := by
    linear_combination h
  exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero 3 hc)

theorem P10_node [CharP F 2] (t : Fin 10) (hc : N.w t 2 ≠ 0) (hA : N.A.eval (N.nx t) ≠ 0) :
    N.P10.eval (N.nx t) = 0 := by
  have h1 := N.node_eq1 t hc
  have h2 := N.node_eq2 t hc
  have ha : N.na t = N.B.eval (N.nx t) / N.A.eval (N.nx t) := by
    rw [eq_div_iff hA]; linear_combination (norm := char2_ring) h1
  rw [ha] at h2
  simp only [P10, Nj, Cc, A, B, eval_add, eval_mul, eval_C, eval_pow, eval_X] at h2 hA ⊢
  have hA' : N.α 2 + N.nx t ^ 2 * N.α 3 ≠ 0 := by rwa [mul_comm (N.nx t ^ 2)]
  field_simp at h2
  linear_combination (norm := char2_ring) h2

end ConeNodes

end OctonionRank
