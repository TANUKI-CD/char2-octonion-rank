import OctonionRank.LowerBound.CuspQuarticBridgeScalar
import OctonionRank.LowerBound.CuspBridgeConic

/-! Field lemmas for building `CuspCore` from the bridge frame, after the basis shift
`A ↦ A + μ² B` on both sides. -/

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

theorem Indep3.shift {u v w : Vec 4 F} (h : Indep3 u v w) (c : F) : Indep3 (u + c • v) v w := by
  intro c₀ c₁ c₂ hc
  obtain ⟨h0, h1, h2⟩ := h c₀ (c₀ * c + c₁) c₂ (by rw [← hc]; module)
  refine ⟨h0, ?_, h2⟩
  rw [h0, zero_mul, zero_add] at h1; exact h1

namespace SideFrame

variable [CharP F 2] [IsAlgClosed F] {P : RegularPairedData F} {s : RegularSide F} {a : Vec 4 F}
  (Q : SideFrame P s a)

/-- The split identity between polar and diagonal roots. -/
theorem split (ha : a ≠ 0)
    (hcf : ∀ t, PairIndependent (s.x t) (s.y t) → a ∈ Submodule.span F {s.x t, s.y t})
    {φ ψ : Vec 4 F} (hφ : dot φ a = 0) (hψ : dot ψ a = 0) (t : Fin 10) :
    dot (Q.ℓ φ) (P.r t) ^ 2 * dot (Q.γ ψ) (P.r t) = dot (Q.ℓ ψ) (P.r t) ^ 2 * dot (Q.γ φ) (P.r t) := by
  have h := side_polar_prop (χ := Q.χ) ha (hcf t) hφ hψ
    (by rw [Q.hγ φ φ hφ hφ t]; ring) (by rw [Q.hγ ψ ψ hψ hψ t]; ring)
  rwa [Q.hℓ, Q.hℓ] at h

end SideFrame

namespace BridgeIn

variable [CharP F 2] [IsAlgClosed F] {P : RegularPairedData F} (B : BridgeIn P) (Fr : B.Frame)

theorem γP_shift (μ : F) :
    B.QP.γ (Fr.φA + μ ^ 2 • Fr.φB) = B.QM.γ B.a + μ ^ 2 • B.QM.γ Fr.ψ₀ := by
  rw [show Fr.φA + μ ^ 2 • Fr.φB = (1 : F) • Fr.φA + μ ^ 2 • Fr.φB by simp,
    B.QP.γ_lin Fr.hφA Fr.hφB, Fr.hA, Fr.hB, one_smul]

theorem γM_shift (μ : F) :
    B.QM.γ (B.a + μ ^ 2 • Fr.ψ₀) = B.QM.γ B.a + μ ^ 2 • B.QM.γ Fr.ψ₀ := by
  rw [show B.a + μ ^ 2 • Fr.ψ₀ = (1 : F) • B.a + μ ^ 2 • Fr.ψ₀ by simp,
    B.QM.γ_lin B.hab Fr.hψ₀, one_smul]

theorem φA'_perp (μ : F) : dot (Fr.φA + μ ^ 2 • Fr.φB) B.a = 0 := by
  rw [show Fr.φA + μ ^ 2 • Fr.φB = (1 : F) • Fr.φA + μ ^ 2 • Fr.φB by simp,
    SideFrame.dot_add_smul, Fr.hφA, Fr.hφB]; ring

theorem ψA'_perp (μ : F) : dot (B.a + μ ^ 2 • Fr.ψ₀) B.b = 0 := by
  rw [show B.a + μ ^ 2 • Fr.ψ₀ = (1 : F) • B.a + μ ^ 2 • Fr.ψ₀ by simp,
    SideFrame.dot_add_smul, B.hab, Fr.hψ₀]; ring

/-- Independence of the images on the plus side after the shift. -/
theorem indPg_shift (μ : F) :
    Indep3 (B.QM.γ B.a + μ ^ 2 • B.QM.γ Fr.ψ₀) (B.QM.γ Fr.ψ₀) (B.QP.γ (B.ν Fr.ψ₃)) :=
  Fr.indPg.shift _

/-- Independence of the plus covectors after the shift. -/
theorem indP_shift (μ : F) : Indep3 (Fr.φA + μ ^ 2 • Fr.φB) Fr.φB (B.ν Fr.ψ₃) :=
  B.QP.indep3_of_γ (B.φA'_perp Fr μ) Fr.hφB (B.ν_perp _)
    (by rw [B.γP_shift Fr μ, Fr.hB]; exact B.indPg_shift Fr μ)

theorem indM_shift (μ : F) : Indep3 (B.a + μ ^ 2 • Fr.ψ₀) Fr.ψ₀ Fr.ψ₃ := Fr.indM.shift _

/-- The four diagonal roots are independent. -/
theorem indep4 (μ : F) : LinearIndependent F ![B.QM.γ B.a + μ ^ 2 • B.QM.γ Fr.ψ₀,
    B.QM.γ Fr.ψ₀, B.QP.γ (B.ν Fr.ψ₃), B.QM.γ Fr.ψ₃] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hc
  have hc3 : c 3 = 0 := by
    by_contra h3
    apply B.y3_not_in_span Fr (-(c 0 / c 3)) (-(c 0 * μ ^ 2 + c 1) / c 3) (-(c 2 / c 3))
    funext i
    have := congrFun hc i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
    field_simp
    linear_combination this
  rw [hc3, zero_smul, add_zero] at hc
  obtain ⟨h0, h1, h2⟩ := B.indPg_shift Fr μ (c 0) (c 1) (c 2) hc
  intro i; fin_cases i
  exacts [h0, h1, h2, hc3]

theorem P_r_ne_zero (t : Fin 10) : P.r t ≠ 0 := by
  classical
  intro h0
  obtain ⟨S, hS3, htS⟩ : ∃ S : Finset (Fin 10), S.card = 3 ∧ t ∉ S := by
    refine ⟨(Finset.univ.erase t).filter (fun s => s.val < (if t.val < 3 then 4 else 3)), ?_, ?_⟩
    · fin_cases t <;> decide
    · simp
  obtain ⟨s₁, s₂, s₃, h12, h13, h23, rfl⟩ := Finset.card_eq_three.mp hS3
  obtain ⟨l, hl, h1, h2, h3⟩ := exists_kill_three (P.r s₁) (P.r s₂) (P.r s₃)
  apply hl
  apply P.r_four l (insert t {s₁, s₂, s₃})
  · rw [Finset.card_insert_of_notMem htS, Finset.card_eq_three.mpr ⟨s₁, s₂, s₃, h12, h13, h23, rfl⟩]
  · intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · rw [h0]; simp [dot]
    exacts [h1, h2, h3]

/-- Homogeneous parameters of the labels in the unshifted basis. -/
theorem homog (t : Fin 10) : ∃ s₀ s₁ : F, (s₀ ≠ 0 ∨ s₁ ≠ 0) ∧
    s₀ ^ 2 * dot (B.QM.γ Fr.ψ₀) (P.r t) + s₁ ^ 2 * dot (B.QM.γ B.a) (P.r t) = 0 ∧
    s₀ * dot (B.QP.ℓ Fr.φB) (P.r t) + s₁ * dot (B.QP.ℓ Fr.φA) (P.r t) = 0 ∧
    s₀ * dot (B.QM.ℓ Fr.ψ₀) (P.r t) + s₁ * dot (B.QM.ℓ B.a) (P.r t) = 0 := by
  have sP := fun {φ ψ} hφ hψ => B.QP.split B.ha B.hcfP (φ := φ) (ψ := ψ) hφ hψ t
  have sM := fun {φ ψ} hφ hψ => B.QM.split B.hb B.hcfM (φ := φ) (ψ := ψ) hφ hψ t
  have h12 := sP Fr.hφA Fr.hφB
  have h13 := sP Fr.hφA (B.ν_perp Fr.ψ₃)
  have h23 := sP Fr.hφB (B.ν_perp Fr.ψ₃)
  have m12 := sM B.hab Fr.hψ₀
  have m13 := sM B.hab Fr.hψ₃
  have m23 := sM Fr.hψ₀ Fr.hψ₃
  rw [Fr.hA, Fr.hB] at h12
  rw [Fr.hA] at h13
  rw [Fr.hB] at h23
  apply param_exists (dot (B.QM.γ B.a) (P.r t)) (dot (B.QM.γ Fr.ψ₀) (P.r t))
    (dot (B.QP.γ (B.ν Fr.ψ₃)) (P.r t)) (dot (B.QM.γ Fr.ψ₃) (P.r t))
    (dot (B.QP.ℓ Fr.φA) (P.r t)) (dot (B.QP.ℓ Fr.φB) (P.r t)) (dot (B.QP.ℓ (B.ν Fr.ψ₃)) (P.r t))
    (dot (B.QM.ℓ B.a) (P.r t)) (dot (B.QM.ℓ Fr.ψ₀) (P.r t)) (dot (B.QM.ℓ Fr.ψ₃) (P.r t))
  · linear_combination -h12
  · linear_combination -h13
  · linear_combination -h23
  · linear_combination -m12
  · linear_combination -m13
  · linear_combination -m23
  · by_contra hall
    push Not at hall
    apply P_r_ne_zero (P := P) t
    apply kill_basis4 (B.indep4 Fr 0)
    intro i; fin_cases i <;> simp [hall.1, hall.2.1, hall.2.2.1, hall.2.2.2]

end BridgeIn

end OctonionRank
