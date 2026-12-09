import OctonionRank.LowerBound.FiveCircuitFinalAdj
import Mathlib.Tactic.Module

/-! Linear-map packaging of the second compression and the Taylor coefficient identities of
its adjugate at the radical input. -/

namespace OctonionRank

open Module Polynomial

set_option linter.unusedSectionVars false

variable {F : Type*} [Field F]

theorem quartic_scalar_coeffs_zero [Infinite F] (a₀ a₁ a₂ a₃ a₄ : F)
    (h : ∀ s : F, a₀ + s * a₁ + s ^ 2 * a₂ + s ^ 3 * a₃ + s ^ 4 * a₄ = 0) :
    a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 0 ∧ a₄ = 0 := by
  let P : F[X] := C a₀ + C a₁ * X + C a₂ * X ^ 2 + C a₃ * X ^ 3 + C a₄ * X ^ 4
  have hP : P = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    have : {x | IsRoot P x} = Set.univ := by
      ext s
      simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true, IsRoot.def]
      have := h s
      simp only [P, eval_add, eval_mul, eval_C, eval_X, eval_pow]
      linear_combination this
    rw [this]
    exact Set.infinite_univ
  have c0 := congrArg (fun p => Polynomial.coeff p 0) hP
  have c1 := congrArg (fun p => Polynomial.coeff p 1) hP
  have c2 := congrArg (fun p => Polynomial.coeff p 2) hP
  have c3 := congrArg (fun p => Polynomial.coeff p 3) hP
  have c4 := congrArg (fun p => Polynomial.coeff p 4) hP
  simp only [P, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X, coeff_zero] at c0 c1 c2 c3 c4
  norm_num at c0 c1 c2 c3 c4
  exact ⟨c0, c1, c2, c3, c4⟩

theorem quartic_vector_coeffs_zero [Infinite F] {n : ℕ} (c₀ c₁ c₂ c₃ c₄ : Vec n F)
    (h : ∀ s : F, c₀ + s • c₁ + s ^ 2 • c₂ + s ^ 3 • c₃ + s ^ 4 • c₄ = 0) :
    c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 ∧ c₄ = 0 := by
  have hc : ∀ j, c₀ j = 0 ∧ c₁ j = 0 ∧ c₂ j = 0 ∧ c₃ j = 0 ∧ c₄ j = 0 := by
    intro j
    apply quartic_scalar_coeffs_zero
    intro s
    have := congrFun (h s) j
    simpa using this
  exact ⟨funext fun j => (hc j).1, funext fun j => (hc j).2.1, funext fun j => (hc j).2.2.1,
    funext fun j => (hc j).2.2.2.1, funext fun j => (hc j).2.2.2.2⟩

section Expand

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {Y Z : Type*} [AddCommGroup Y] [Module F Y] [AddCommGroup Z] [Module F Z]

theorem slice_expand4 (B : Y →ₗ[F] (ι → F)) (C : (ι → F) →ₗ[F] Z) (a b : ι → F)
    (g₀ g₁ g₂ g₃ : Y) (s : F) :
    C (termDiagonal (a + s • b) (B (g₀ + s • g₁ + s ^ 2 • g₂ + s ^ 3 • g₃))) =
      C (termDiagonal a (B g₀)) + s • (C (termDiagonal a (B g₁)) + C (termDiagonal b (B g₀))) +
        s ^ 2 • (C (termDiagonal a (B g₂)) + C (termDiagonal b (B g₁))) +
        s ^ 3 • (C (termDiagonal a (B g₃)) + C (termDiagonal b (B g₂))) +
          s ^ 4 • C (termDiagonal b (B g₃)) := by
  simp only [termDiagonal_add, termDiagonal_smul', map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply]
  module

theorem adj_expand4 (B : Y →ₗ[F] (ι → F)) (C : (ι → F) →ₗ[F] Z) (a b : ι → F)
    (G₀ G₁ G₂ G₃ : Z →ₗ[F] Y) (x : Y) (s : F) :
    (G₀ + s • G₁ + s ^ 2 • G₂ + s ^ 3 • G₃) (C (termDiagonal (a + s • b) (B x))) =
      G₀ (C (termDiagonal a (B x))) +
        s • (G₁ (C (termDiagonal a (B x))) + G₀ (C (termDiagonal b (B x)))) +
        s ^ 2 • (G₂ (C (termDiagonal a (B x))) + G₁ (C (termDiagonal b (B x)))) +
        s ^ 3 • (G₃ (C (termDiagonal a (B x))) + G₂ (C (termDiagonal b (B x)))) +
          s ^ 4 • G₃ (C (termDiagonal b (B x))) := by
  simp only [termDiagonal_add, termDiagonal_smul', map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply]
  module

end Expand

/-- `adjTri` as a linear map in its vector argument. -/
def triMap (q b p c w₁ w₂ w₃ : Vec 8 F) : Vec 8 F →ₗ[F] Vec 8 F where
  toFun t := adjTri q b p c w₁ w₂ w₃ t
  map_add' t t' := adjTri_add_arg q b p c w₁ w₂ w₃ t t'
  map_smul' k t := adjTri_smul_arg q b p c w₁ w₂ w₃ t k

variable [CharP F 2] [IsAlgClosed F]

namespace FiveFinal

variable {d : Decomposition (zornTensor : Tensor 8 8 8 F) 18} {E : Finset (Fin 18)}
  {u v : Vec 8 F} {e₁ e₂ : Fin 18} {y z : Vec 8 F} {sp : FiveSparse d E u v e₁ e₂ y z}
  {x : Vec 8 F} {i j k : Fin 18}

/-- The adjugate at `w` as a map `Z₂ → Y₂`. -/
noncomputable def adjMap2 (ff : FiveFinal sp x i j k) (w : Vec 8 F) : ff.Z2 →ₗ[F] ff.Y2 :=
  LinearMap.codRestrict ff.Y2
    (triMap (d.b e₁) (d.b j) (d.c e₂) (d.c k) w w w ∘ₗ ff.Z2.subtype)
    (fun t => adjTri_diag_mem _ _ _ _ w t)

theorem adjMap2_apply (ff : FiveFinal sp x i j k) (w : Vec 8 F) (t : ff.Z2) :
    ((ff.adjMap2 w t : ff.Y2) : Vec 8 F) = ff.adj2 w t := rfl

/-- The linear Taylor coefficient. -/
noncomputable def adjLinMap2 (ff : FiveFinal sp x i j k) : ff.H →ₗ[F] (ff.Z2 →ₗ[F] ff.Y2) where
  toFun w := LinearMap.codRestrict ff.Y2
    ((triMap (d.b e₁) (d.b j) (d.c e₂) (d.c k) w x x +
      triMap (d.b e₁) (d.b j) (d.c e₂) (d.c k) x w x +
      triMap (d.b e₁) (d.b j) (d.c e₂) (d.c k) x x w) ∘ₗ ff.Z2.subtype)
    (fun t => adjLin_mem _ _ _ _ x w t)
  map_add' w w' := by
    apply LinearMap.ext; intro t; apply Subtype.ext
    exact adjLin_add _ _ _ _ x w w' t
  map_smul' c w := by
    apply LinearMap.ext; intro t; apply Subtype.ext
    exact adjLin_smul _ _ _ _ x w t c

theorem adjLinMap2_apply (ff : FiveFinal sp x i j k) (w : ff.H) (t : ff.Z2) :
    ((ff.adjLinMap2 w t : ff.Y2) : Vec 8 F) =
      adjLin (d.b e₁) (d.b j) (d.c e₂) (d.c k) x w t := rfl

/-- The quadratic Taylor coefficient. -/
noncomputable def adjQuadMap2 (ff : FiveFinal sp x i j k) (w : Vec 8 F) : ff.Z2 →ₗ[F] ff.Y2 :=
  LinearMap.codRestrict ff.Y2
    ((triMap (d.b e₁) (d.b j) (d.c e₂) (d.c k) w w x +
      triMap (d.b e₁) (d.b j) (d.c e₂) (d.c k) w x w +
      triMap (d.b e₁) (d.b j) (d.c e₂) (d.c k) x w w) ∘ₗ ff.Z2.subtype)
    (fun t => adjQuad_mem _ _ _ _ x w t)

theorem adjMap2_expand (ff : FiveFinal sp x i j k) (w : ff.H) (s : F) :
    ff.adjMap2 (x + s • (w : Vec 8 F)) = ff.adjMap2 x + s • ff.adjLinMap2 w +
      s ^ 2 • ff.adjQuadMap2 w + s ^ 3 • ff.adjMap2 w := by
  apply LinearMap.ext; intro t; apply Subtype.ext
  change adjTri _ _ _ _ (x + s • (w : Vec 8 F)) (x + s • (w : Vec 8 F)) (x + s • (w : Vec 8 F)) t = _
  rw [adjTri_expand]
  rfl

/-- The weights of the eight labels on `H`. -/
def wtsMap2 (ff : FiveFinal sp x i j k) : ff.H →ₗ[F] (ff.core2 → F) :=
  LinearMap.pi fun s => (dotLinear (d.a s.1)).comp ff.H.subtype

theorem wts2_add_smul (ff : FiveFinal sp x i j k) (w : Vec 8 F) (s : F) :
    ff.wts2 (x + s • w) = ff.wts2 x + s • ff.wts2 w := by
  funext m
  change dot (d.a m.1) (x + s • w) = _
  rw [fiveCircuit_dot_add_right, fiveCircuit_dot_smul_right]
  rfl

end FiveFinal

end OctonionRank
