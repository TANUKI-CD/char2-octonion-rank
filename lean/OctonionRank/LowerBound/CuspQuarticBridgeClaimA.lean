import OctonionRank.LowerBound.CuspQuarticBridgeKer

/-! Claim A: the Hodge polar forms are dependent.  There is a minus covector `ψ₀ ⊥ b`,
independent of `a`, with `γ₋a ∧ γ₋ψ₀ = γ₊b ∧ γ₊ν(ψ₀)`.  Otherwise the two Hodge polar forms
`B_ψ = γ₋a ∧ γ₋ψ + γ₊b ∧ γ₊ν(ψ)` of a basis are independent, the range of `X` is their common
annihilator, and the kernel of `X` is all of `V_Z`; then `K₊ ∧ K₋`, and afterwards `K₊ ∧ m`, lie in
the range of `X` and in its kernel, which is impossible. -/

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

namespace SideFrame

variable [CharP F 2] [IsAlgClosed F] {P : RegularPairedData F} {s : RegularSide F} {a : Vec 4 F}
  (Q : SideFrame P s a)

theorem γ_lin3 {g : Fin 3 → Vec 4 F} (hg : ∀ k, dot (g k) a = 0) (d : Fin 3 → F) :
    Q.γ (∑ k, d k • g k) = ∑ k, d k • Q.γ (g k) := by
  have h01 : dot (d 0 • g 0 + d 1 • g 1) a = 0 := by
    rw [dot_add_smul, hg 0, hg 1]; ring
  have e : ∑ k, d k • g k = (1 : F) • (d 0 • g 0 + d 1 • g 1) + d 2 • g 2 := by
    simp [Fin.sum_univ_three]
  rw [e, Q.γ_lin h01 (hg 2), Q.γ_lin (hg 0) (hg 1)]
  simp [Fin.sum_univ_three]

/-- A common kernel vector of the diagonal roots. -/
theorem exists_kernel (ha : a ≠ 0) : ∃ K : Vec 4 F, K ≠ 0 ∧ ∀ φ, dot φ a = 0 → dot (Q.γ φ) K = 0 := by
  obtain ⟨i₀, hi₀⟩ := exists_ne_zero_coord ha
  let g : Fin 3 → Vec 4 F := fun k => perpVec a i₀ (i₀.succAbove k)
  have hg := perpVec_linearIndependent (a := a) hi₀
  have hga : ∀ k, dot (g k) a = 0 := fun k => dot_perpVec _ _ _
  obtain ⟨K, hK, h0, h1, h2⟩ := exists_kill_three (Q.γ (g 0)) (Q.γ (g 1)) (Q.γ (g 2))
  refine ⟨K, hK, fun φ hφ => ?_⟩
  obtain ⟨d, rfl⟩ := exists_coeff_of_perp hg ha hga hφ
  rw [Q.γ_lin3 hga, dot_comm']
  simp only [dot, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
  have e0 : ∑ x, K x * Q.γ (g 0) x = 0 := h0
  have e1 : ∑ x, K x * Q.γ (g 1) x = 0 := h1
  have e2 : ∑ x, K x * Q.γ (g 2) x = 0 := h2
  calc ∑ x, K x * (d 0 * Q.γ (g 0) x + d 1 * Q.γ (g 1) x + d 2 * Q.γ (g 2) x)
      = d 0 * ∑ x, K x * Q.γ (g 0) x + d 1 * ∑ x, K x * Q.γ (g 1) x +
        d 2 * ∑ x, K x * Q.γ (g 2) x := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = 0 := by rw [e0, e1, e2]; ring

end SideFrame

namespace BridgeIn

variable [CharP F 2] [IsAlgClosed F] {P : RegularPairedData F} (B : BridgeIn P)

/-- Two minus covectors completing `a` to a basis of `b^⊥`. -/
theorem exists_two : ∃ ψ₁ ψ₂ : Vec 4 F, dot ψ₁ B.b = 0 ∧ dot ψ₂ B.b = 0 ∧
    ∀ c₀ c₁ c₂ : F, c₀ • B.a + c₁ • ψ₁ + c₂ • ψ₂ = 0 → c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 := by
  obtain ⟨j₀, hj₀⟩ := exists_ne_zero_coord B.hb
  let g : Fin 3 → Vec 4 F := fun k => perpVec B.b j₀ (j₀.succAbove k)
  have hg := perpVec_linearIndependent (a := B.b) hj₀
  have hgb : ∀ k, dot (g k) B.b = 0 := fun k => dot_perpVec _ _ _
  obtain ⟨d, hd⟩ := exists_coeff_of_perp hg B.hb hgb B.hab
  have hli := Fintype.linearIndependent_iff.mp hg
  have hd0 : ∃ k, d k ≠ 0 := by
    by_contra h; push Not at h; apply B.ha; rw [hd]; simp [h]
  obtain ⟨k₀, hk₀⟩ := hd0
  have key : ∀ (k₁ k₂ : Fin 3), k₀ ≠ k₁ → k₀ ≠ k₂ → k₁ ≠ k₂ → ∀ c₀ c₁ c₂ : F,
      c₀ • B.a + c₁ • g k₁ + c₂ • g k₂ = 0 → c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 := by
    intro k₁ k₂ h1 h2 h12 c₀ c₁ c₂ h
    have hsum : ∑ k, (c₀ * d k + (if k = k₁ then c₁ else 0) + (if k = k₂ then c₂ else 0)) • g k
        = 0 := by
      rw [← h, hd]
      simp only [add_smul, Finset.sum_add_distrib, Finset.smul_sum, smul_smul, ite_smul,
        zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rfl
    have hc := hli _ hsum
    have e0 := hc k₀
    simp [Ne.symm h1, Ne.symm h2, h1, h2] at e0
    have hc0 : c₀ = 0 := e0.resolve_right hk₀
    have e1 := hc k₁
    have e2 := hc k₂
    simp [hc0, h12, Ne.symm h12] at e1 e2
    exact ⟨hc0, e1, e2⟩
  fin_cases k₀
  · exact ⟨g 1, g 2, hgb 1, hgb 2, key 1 2 (by decide) (by decide) (by decide)⟩
  · exact ⟨g 0, g 2, hgb 0, hgb 2, key 0 2 (by decide) (by decide) (by decide)⟩
  · exact ⟨g 0, g 1, hgb 0, hgb 1, key 0 1 (by decide) (by decide) (by decide)⟩

/-- The Hodge polar form of a minus covector. -/
def Bm (ψ : Vec 4 F) : Matrix (Fin 4) (Fin 4) F :=
  wedge (B.QM.γ B.a) (B.QM.γ ψ) + wedge (B.QP.γ B.b) (B.QP.γ (B.ν ψ))

theorem Bm_lin {ψ ψ' : Vec 4 F} (hψ : dot ψ B.b = 0) (hψ' : dot ψ' B.b = 0) (c d : F) :
    B.Bm (c • ψ + d • ψ') = c • B.Bm ψ + d • B.Bm ψ' := by
  unfold Bm
  rw [B.QM.γ_lin hψ hψ', B.ν_lin, B.QP.γ_lin (B.ν_perp ψ) (B.ν_perp ψ')]
  ext i j
  simp only [wedge_apply, Matrix.add_apply, Matrix.smul_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  ring

/-- The Hodge functional of a minus covector. -/
def fm (ψ : Vec 4 F) : Matrix (Fin 4) (Fin 4) F →ₗ[F] F where
  toFun N := bil N (B.QM.γ B.a) (B.QM.γ ψ) + bil N (B.QP.γ B.b) (B.QP.γ (B.ν ψ))
  map_add' N N' := by simp only [bil, Matrix.add_apply]; simp only [mul_add, add_mul,
    Finset.sum_add_distrib]; ring
  map_smul' c N := by
    simp only [bil, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem fm_X (ψ : Vec 4 F) (hψ : dot ψ B.b = 0) (v : Vec 6 F) : B.fm ψ (P.X v) = 0 := by
  change bil (P.X v) (B.QM.γ B.a) (B.QM.γ ψ) + bil (P.X v) (B.QP.γ B.b) (B.QP.γ (B.ν ψ)) = 0
  rw [B.hodgeX v hψ]
  linear_combination bil (P.X v) (B.QP.γ B.b) (B.QP.γ (B.ν ψ)) * two_eq_zero_field (F := F)

theorem Bm_entry (ψ : Vec 4 F) (k l : Fin 4) :
    B.Bm ψ k l = B.fm ψ (wedge (Pi.single k 1) (Pi.single l 1)) := by
  change B.Bm ψ k l = bil (wedge (Pi.single k 1) (Pi.single l 1)) (B.QM.γ B.a) (B.QM.γ ψ) +
    bil (wedge (Pi.single k 1) (Pi.single l 1)) (B.QP.γ B.b) (B.QP.γ (B.ν ψ))
  rw [bil_wedge, bil_wedge, Bm]
  simp only [Matrix.add_apply, wedge_apply, dot_single_left', dot_single_right]
  ring

end BridgeIn

end OctonionRank
