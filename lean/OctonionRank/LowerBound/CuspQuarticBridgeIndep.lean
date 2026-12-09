import OctonionRank.LowerBound.CuspQuarticBridgeFrame

/-! The plus and minus diagonal-root spaces differ: the minus third root `γ₋ψ₃` is not in the
span of `γ₋a, γ₋ψ₀, γ₊ν₃`.  Otherwise both diagonal-root spaces equal one three-dimensional space
`U`, and the `v` with `X v` vanishing on `U × U` (codimension at most three) all lie in `V_Z`,
which has dimension at most two. -/

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

theorem bil_symm_alt [CharP F 2] {M : Matrix (Fin 4) (Fin 4) F} (hM : IsAltMatrix M)
    (u v : Vec 4 F) : bil M u v = bil M v u := by
  simp only [bil]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hM.2 j i]; ring

/-- An alternating form vanishing on the pairs of a triple vanishes on its span. -/
theorem bil_span3 [CharP F 2] {M : Matrix (Fin 4) (Fin 4) F} (hM : IsAltMatrix M)
    {e₀ e₁ e₂ : Vec 4 F} (h01 : bil M e₀ e₁ = 0) (h02 : bil M e₀ e₂ = 0)
    (h12 : bil M e₁ e₂ = 0) (c₀ c₁ c₂ d₀ d₁ d₂ : F) :
    bil M (c₀ • e₀ + c₁ • e₁ + c₂ • e₂) (d₀ • e₀ + d₁ • e₁ + d₂ • e₂) = 0 := by
  simp only [bil_add_left, bil_add_right, bil_smul_left, bil_smul_right,
    bil_alt_self hM, h01, h02, h12, bil_symm_alt hM e₁ e₀, bil_symm_alt hM e₂ e₀,
    bil_symm_alt hM e₂ e₁]
  ring

/-- The bilinear form evaluation as a linear functional of the matrix. -/
def bilL (u v : Vec 4 F) : Matrix (Fin 4) (Fin 4) F →ₗ[F] F where
  toFun M := bil M u v
  map_add' M N := by simp only [bil, Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' c M := by
    simp only [bil, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

namespace BridgeIn

variable [CharP F 2] [IsAlgClosed F] {P : RegularPairedData F} (B : BridgeIn P) (Fr : B.Frame)

theorem plus_in_span {φ : Vec 4 F} (hφ : dot φ B.a = 0) :
    ∃ c₀ c₁ c₂ : F, B.QP.γ φ = c₀ • B.QM.γ B.a + c₁ • B.QM.γ Fr.ψ₀ + c₂ • B.QP.γ (B.ν Fr.ψ₃) := by
  have hind : Indep3 Fr.φA Fr.φB (B.ν Fr.ψ₃) :=
    B.QP.indep3_of_γ Fr.hφA Fr.hφB (B.ν_perp _) (by rw [Fr.hA, Fr.hB]; exact Fr.indPg)
  obtain ⟨d, hd⟩ := exists_coeff_of_perp (g := ![Fr.φA, Fr.φB, B.ν Fr.ψ₃])
    hind.linearIndependent B.ha (fun k => by fin_cases k <;> simp [Fr.hφA, Fr.hφB, B.ν_perp]) hφ
  refine ⟨d 0, d 1, d 2, ?_⟩
  rw [hd]
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  rw [B.QP.γ_lin3' Fr.hφA Fr.hφB (B.ν_perp _), Fr.hA, Fr.hB]

theorem minus_in_span {ψ : Vec 4 F} (hψ : dot ψ B.b = 0) :
    ∃ c₀ c₁ c₂ : F, B.QM.γ ψ = c₀ • B.QM.γ B.a + c₁ • B.QM.γ Fr.ψ₀ + c₂ • B.QM.γ Fr.ψ₃ := by
  obtain ⟨d, hd⟩ := exists_coeff_of_perp (g := ![B.a, Fr.ψ₀, Fr.ψ₃])
    Fr.indM.linearIndependent B.hb (fun k => by fin_cases k <;> simp [B.hab, Fr.hψ₀, Fr.hψ₃]) hψ
  refine ⟨d 0, d 1, d 2, ?_⟩
  rw [hd]
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  rw [B.QM.γ_lin3' B.hab Fr.hψ₀ Fr.hψ₃]

/-- The minus third root is outside the plus root space. -/
theorem y3_not_in_span (d₀ d₁ d₂ : F) :
    B.QM.γ Fr.ψ₃ ≠ d₀ • B.QM.γ B.a + d₁ • B.QM.γ Fr.ψ₀ + d₂ • B.QP.γ (B.ν Fr.ψ₃) := by
  intro hy
  set e₀ := B.QM.γ B.a
  set e₁ := B.QM.γ Fr.ψ₀
  set e₂ := B.QP.γ (B.ν Fr.ψ₃)
  let T : Vec 6 F →ₗ[F] (Fin 3 → F) :=
    LinearMap.pi ![(bilL e₀ e₁).comp P.XLin, (bilL e₀ e₂).comp P.XLin, (bilL e₁ e₂).comp P.XLin]
  have hker : LinearMap.ker T ≤ B.VZ := by
    intro v hv
    rw [LinearMap.mem_ker] at hv
    have h01 : bil (P.X v) e₀ e₁ = 0 := congrFun hv 0
    have h02 : bil (P.X v) e₀ e₂ = 0 := congrFun hv 1
    have h12 : bil (P.X v) e₁ e₂ = 0 := congrFun hv 2
    have hspan := bil_span3 (P.X_isAlt v) h01 h02 h12
    apply B.mem_VZ
    · intro φ φ' hφ hφ'
      obtain ⟨c₀, c₁, c₂, hc⟩ := B.plus_in_span Fr hφ
      obtain ⟨d₀', d₁', d₂', hd⟩ := B.plus_in_span Fr hφ'
      rw [hc, hd]; exact hspan _ _ _ _ _ _
    · intro ψ ψ' hψ hψ'
      obtain ⟨c₀, c₁, c₂, hc⟩ := B.minus_in_span Fr hψ
      obtain ⟨d₀', d₁', d₂', hd⟩ := B.minus_in_span Fr hψ'
      have e1 : c₀ • e₀ + c₁ • e₁ + c₂ • B.QM.γ Fr.ψ₃ =
          (c₀ + c₂ * d₀) • e₀ + (c₁ + c₂ * d₁) • e₁ + (c₂ * d₂) • e₂ := by
        rw [hy]; module
      have e2 : d₀' • e₀ + d₁' • e₁ + d₂' • B.QM.γ Fr.ψ₃ =
          (d₀' + d₂' * d₀) • e₀ + (d₁' + d₂' * d₁) • e₁ + (d₂' * d₂) • e₂ := by
        rw [hy]; module
      rw [hc, hd, e1, e2]; exact hspan _ _ _ _ _ _
  have hrn := LinearMap.finrank_range_add_finrank_ker T
  have hr : finrank F (LinearMap.range T) ≤ 3 := by
    have := Submodule.finrank_le (LinearMap.range T)
    rwa [Module.finrank_fin_fun] at this
  rw [Module.finrank_fin_fun] at hrn
  have := Submodule.finrank_mono hker
  have := B.finrank_VZ
  omega

end BridgeIn

end OctonionRank
