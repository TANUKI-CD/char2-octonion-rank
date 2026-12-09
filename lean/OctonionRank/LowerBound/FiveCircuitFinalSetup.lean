import OctonionRank.LowerBound.FiveCircuitFinalChoice

/-! The second compression in the exclusion of five-circuits.

Input space `Y₂ = ker q ∩ ker β_j`, output space `Z₂ = ker z ∩ ker φ` with `φ = q L̄_x`, and the
projection `P₂ t = t - z(t) p - (φ(t)/φ(c_k)) c_k` onto `Z₂` killing `p` and `c_k`. On the
hyperplane `H = W ∩ ker α_i` the eight labels of `core \ {i,j,k}` compute `P₂ L_w` on `Y₂`.
The adjugate comes from the two-by-two minor `m(w) = [[λ, μ], [τ, ω]]` of `L̄_w`:
`Adj(w) t = det m · L̄_w t - (ω q(L̄_w t) - μ β_j(L̄_w t)) L̄_w p - (λ β_j(L̄_w t) - τ q(L̄_w t)) L̄_w c_k`,
written as `T(w,w,w)` for an explicit trilinear `T`. -/

namespace OctonionRank

open Module

set_option linter.unusedSectionVars false

variable {F : Type*} [Field F]

/-- The linear form `w ↦ f(L̄_w g)`. -/
def conjForm (f g w : Vec 8 F) : F := dot f (zorn (zornConjugate w) g)

theorem conjForm_add_smul (f g x w : Vec 8 F) (s : F) :
    conjForm f g (x + s • w) = conjForm f g x + s * conjForm f g w := by
  unfold conjForm
  rw [FiveSparse.conj_left_add_smul, fiveCircuit_dot_add_right, fiveCircuit_dot_smul_right]

theorem conjForm_add (f g w w' : Vec 8 F) :
    conjForm f g (w + w') = conjForm f g w + conjForm f g w' := by
  have := conjForm_add_smul f g w w' 1
  rwa [one_smul, one_mul] at this

theorem conj_left_smul' (w t : Vec 8 F) (k : F) :
    zorn (zornConjugate (k • w)) t = k • zorn (zornConjugate w) t := by
  have := FiveSparse.conj_left_add_smul 0 w t k
  rwa [zero_add, show zornConjugate (0 : Vec 8 F) = 0 by
    funext i; fin_cases i <;> simp [zornConjugate], show zorn 0 t = 0 by
    funext i; fin_cases i <;> simp [zorn], zero_add] at this

theorem conjForm_smul (f g w : Vec 8 F) (c : F) : conjForm f g (c • w) = c * conjForm f g w := by
  unfold conjForm
  rw [conj_left_smul', fiveCircuit_dot_smul_right]


theorem conjForm_add_arg (f w g g' : Vec 8 F) :
    conjForm f (g + g') w = conjForm f g w + conjForm f g' w := by
  simp only [conjForm, zorn_add_right, fiveCircuit_dot_add_right]

theorem conjForm_smul_arg (f w g : Vec 8 F) (c : F) :
    conjForm f (c • g) w = c * conjForm f g w := by
  simp only [conjForm, zorn_smul_right, fiveCircuit_dot_smul_right]

/-- The trilinear map whose diagonal is the adjugate of the second compression. -/
def adjTri (q b p c w₁ w₂ w₃ t : Vec 8 F) : Vec 8 F :=
  (conjForm q p w₁ * conjForm b c w₂ - conjForm q c w₁ * conjForm b p w₂) •
      zorn (zornConjugate w₃) t -
    (conjForm b c w₁ * conjForm q t w₂ - conjForm q c w₁ * conjForm b t w₂) •
      zorn (zornConjugate w₃) p -
    (conjForm q p w₁ * conjForm b t w₂ - conjForm b p w₁ * conjForm q t w₂) •
      zorn (zornConjugate w₃) c

/-- The determinant of the minor as a bilinear form. -/
def minorDet (q b p c w₁ w₂ : Vec 8 F) : F :=
  conjForm q p w₁ * conjForm b c w₂ - conjForm q c w₁ * conjForm b p w₂

theorem adjTri_expand (q b p c x w t : Vec 8 F) (s : F) :
    adjTri q b p c (x + s • w) (x + s • w) (x + s • w) t =
      adjTri q b p c x x x t +
      s • (adjTri q b p c w x x t + adjTri q b p c x w x t + adjTri q b p c x x w t) +
      s ^ 2 • (adjTri q b p c w w x t + adjTri q b p c w x w t + adjTri q b p c x w w t) +
      s ^ 3 • adjTri q b p c w w w t := by
  simp only [adjTri, conjForm_add_smul, FiveSparse.conj_left_add_smul]
  funext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem minorDet_expand (q b p c x w : Vec 8 F) (s : F) :
    minorDet q b p c (x + s • w) (x + s • w) =
      minorDet q b p c x x + s * (minorDet q b p c w x + minorDet q b p c x w) +
        s ^ 2 * minorDet q b p c w w := by
  simp only [minorDet, conjForm_add_smul]
  ring

/-- The linear Taylor coefficient of the adjugate. -/
def adjLin (q b p c x w t : Vec 8 F) : Vec 8 F :=
  adjTri q b p c w x x t + adjTri q b p c x w x t + adjTri q b p c x x w t

/-- The quadratic Taylor coefficient of the adjugate. -/
def adjQuad (q b p c x w t : Vec 8 F) : Vec 8 F :=
  adjTri q b p c w w x t + adjTri q b p c w x w t + adjTri q b p c x w w t

theorem adjLin_add (q b p c x w w' t : Vec 8 F) :
    adjLin q b p c x (w + w') t = adjLin q b p c x w t + adjLin q b p c x w' t := by
  have h1 := FiveSparse.conj_left_add_smul w w' t 1
  have h2 := FiveSparse.conj_left_add_smul w w' p 1
  have h3 := FiveSparse.conj_left_add_smul w w' c 1
  rw [one_smul, one_smul] at h1 h2 h3
  simp only [adjLin, adjTri, conjForm_add, h1, h2, h3]
  funext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem adjLin_smul (q b p c x w t : Vec 8 F) (k : F) :
    adjLin q b p c x (k • w) t = k • adjLin q b p c x w t := by
  simp only [adjLin, adjTri, conjForm_smul, conj_left_smul']
  funext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem adjTri_add_arg (q b p c w₁ w₂ w₃ t t' : Vec 8 F) :
    adjTri q b p c w₁ w₂ w₃ (t + t') = adjTri q b p c w₁ w₂ w₃ t + adjTri q b p c w₁ w₂ w₃ t' := by
  simp only [adjTri, conjForm_add_arg, zorn_add_right]
  funext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem adjTri_smul_arg (q b p c w₁ w₂ w₃ t : Vec 8 F) (k : F) :
    adjTri q b p c w₁ w₂ w₃ (k • t) = k • adjTri q b p c w₁ w₂ w₃ t := by
  simp only [adjTri, conjForm_smul_arg, zorn_smul_right]
  funext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

end OctonionRank

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

/-- The data of the final compression. -/
structure FiveFinal {d : Decomposition (zornTensor : Tensor 8 8 8 F) 18} {E : Finset (Fin 18)}
    {u v : Vec 8 F} {e₁ e₂ : Fin 18} {y z : Vec 8 F} (sp : FiveSparse d E u v e₁ e₂ y z)
    (x : Vec 8 F) (i j k : Fin 18) : Prop where
  hxR : x ∈ pairOrthogonal (labelKernel d.a E) u v
  hx : x ≠ 0
  hi : i ∈ sp.core
  hix : dot (d.a i) x = 0
  hj : j ∈ sp.core
  hk : k ∈ sp.core
  hji : j ≠ i
  hki : k ≠ i
  hjk : j ≠ k
  hτ : dot (d.b j) (zorn (zornConjugate x) (d.c e₂)) ≠ 0
  hμ : dot (d.b e₁) (zorn (zornConjugate x) (d.c k)) ≠ 0
  hG : ∀ s ∈ sp.core, ∀ s' ∈ sp.core, s ≠ i → s' ≠ i → dot (d.a s) x = 0 →
    dot (d.a s') x = 0 → s = s'
  hlam : ∀ r ∈ pairOrthogonal (labelKernel d.a E) u v, sp.lam r = 0

namespace FiveFinal

variable {d : Decomposition (zornTensor : Tensor 8 8 8 F) 18} {E : Finset (Fin 18)}
  {u v : Vec 8 F} {e₁ e₂ : Fin 18} {y z : Vec 8 F} {sp : FiveSparse d E u v e₁ e₂ y z}
  {x : Vec 8 F} {i j k : Fin 18}

/-- `φ = q ∘ L̄_x`. -/
def phiL (_ : FiveFinal sp x i j k) : Vec 8 F →ₗ[F] F :=
  dotLinear (d.b e₁) ∘ₗ zornLeft (zornConjugate x)

theorem phiL_apply (ff : FiveFinal sp x i j k) (t : Vec 8 F) :
    ff.phiL t = dot (d.b e₁) (zorn (zornConjugate x) t) := rfl

/-- The projection `P₂`. -/
noncomputable def proj2 (ff : FiveFinal sp x i j k) : Vec 8 F →ₗ[F] Vec 8 F :=
  LinearMap.id - (dotLinear z).smulRight (d.c e₂) -
    ((ff.phiL (d.c k))⁻¹ • ff.phiL).smulRight (d.c k)

theorem proj2_apply (ff : FiveFinal sp x i j k) (t : Vec 8 F) :
    ff.proj2 t = t - dot t z • d.c e₂ - ((ff.phiL (d.c k))⁻¹ * ff.phiL t) • d.c k := by
  simp only [proj2, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smulRight_apply,
    LinearMap.smul_apply, smul_eq_mul]
  rw [show dotLinear z t = dot t z from fiveCircuit_dot_comm z t]

/-- The input space `Y₂`. -/
def Y2 (_ : FiveFinal sp x i j k) : Submodule F (Vec 8 F) :=
  sp.U ⊓ LinearMap.ker (dotLinear (d.b j))

/-- The output space `Z₂`. -/
def Z2 (ff : FiveFinal sp x i j k) : Submodule F (Vec 8 F) :=
  sp.V ⊓ LinearMap.ker ff.phiL

/-- The eight remaining labels. -/
def core2 (_ : FiveFinal sp x i j k) : Finset (Fin 18) :=
  ((sp.core.erase i).erase j).erase k

/-- The direction hyperplane. -/
def H (_ : FiveFinal sp x i j k) : Submodule F (Vec 8 F) :=
  labelKernel d.a E ⊓ LinearMap.ker (dotLinear (d.a i))

/-- The adjugate of the second compression. -/
def adj2 (_ : FiveFinal sp x i j k) (w t : Vec 8 F) : Vec 8 F :=
  adjTri (d.b e₁) (d.b j) (d.c e₂) (d.c k) w w w t

/-- The determinant of the minor. -/
def det2 (_ : FiveFinal sp x i j k) (w : Vec 8 F) : F :=
  minorDet (d.b e₁) (d.b j) (d.c e₂) (d.c k) w w

end FiveFinal

end OctonionRank
