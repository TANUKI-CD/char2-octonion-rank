import OctonionRank.LowerBound.CuspQuarticBridgeInj

/-! Linear-independence tools for the bridge frame, which is built in
`CuspQuarticBridgeFrame`.  From Claim A: the minus covectors `a, ψ₀` and plus covectors
`φA, φB` (combinations of `b` and `ν(ψ₀)`) have equal diagonal-root images
`p₁ = γ₋a = γ₊φA`, `p₂ = γ₋ψ₀ = γ₊φB`, spanning the shared plane `P`.  A third minus covector
`ψ₃` completes `a, ψ₀` to a basis of `b^⊥`, and `ν₃ = ν(ψ₃)` completes `φA, φB` to a basis of
`a^⊥`. -/

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

/-- Three-term linear independence. -/
def Indep3 (u v w : Vec 4 F) : Prop := ∀ c₀ c₁ c₂ : F, c₀ • u + c₁ • v + c₂ • w = 0 → c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0

theorem dot_lin3 (u v w z : Vec 4 F) (c₀ c₁ c₂ : F) :
    dot (c₀ • u + c₁ • v + c₂ • w) z = c₀ * dot u z + c₁ * dot v z + c₂ * dot w z := by
  simp only [dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem Indep3.linearIndependent {u v w : Vec 4 F} (h : Indep3 u v w) :
    LinearIndependent F ![u, v, w] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have := h (c 0) (c 1) (c 2) (by simpa [Fin.sum_univ_three] using hc)
  intro i; fin_cases i
  exacts [this.1, this.2.1, this.2.2]

namespace SideFrame

variable [CharP F 2] [IsAlgClosed F] {P : RegularPairedData F} {s : RegularSide F} {a : Vec 4 F}
  (Q : SideFrame P s a)

theorem γ_lin3' {u v w : Vec 4 F} (hu : dot u a = 0) (hv : dot v a = 0) (hw : dot w a = 0)
    (c₀ c₁ c₂ : F) : Q.γ (c₀ • u + c₁ • v + c₂ • w) = c₀ • Q.γ u + c₁ • Q.γ v + c₂ • Q.γ w := by
  have huv : dot (c₀ • u + c₁ • v) a = 0 := by rw [SideFrame.dot_add_smul, hu, hv]; ring
  rw [show c₀ • u + c₁ • v + c₂ • w = (1 : F) • (c₀ • u + c₁ • v) + c₂ • w by simp,
    Q.γ_lin huv hw, Q.γ_lin hu hv, one_smul]

/-- Independent covectors annihilating `a` have independent diagonal roots. -/
theorem γ_indep3 (hα : s.α = P.α) (ha : a ≠ 0) {u v w : Vec 4 F} (hu : dot u a = 0)
    (hv : dot v a = 0) (hw : dot w a = 0) (h : Indep3 u v w) : Indep3 (Q.γ u) (Q.γ v) (Q.γ w) := by
  intro c₀ c₁ c₂ hc
  apply h
  apply Q.γ_inj hα ha (by rw [dot_lin3, hu, hv, hw]; ring)
  rw [Q.γ_lin3' hu hv hw, hc]

/-- Covectors annihilating `a` with independent diagonal roots are independent. -/
theorem indep3_of_γ {u v w : Vec 4 F} (hu : dot u a = 0) (hv : dot v a = 0) (hw : dot w a = 0)
    (h : Indep3 (Q.γ u) (Q.γ v) (Q.γ w)) : Indep3 u v w := by
  intro c₀ c₁ c₂ hc
  apply h
  rw [← Q.γ_lin3' hu hv hw, hc]
  have := Q.γ_lin (φ := 0) (ψ := 0) (by simp [dot]) (by simp [dot]) 0 0
  simpa using this

theorem ℓ_zero : Q.ℓ 0 = 0 := by
  have h := Q.ℓ_semi 0 0 1
  simpa using h

theorem ℓ_smul (c : F) (ψ : Vec 4 F) : Q.ℓ (c ^ 2 • ψ) = c • Q.ℓ ψ := by
  have h := Q.ℓ_semi 0 ψ c
  rwa [zero_add, Q.ℓ_zero, zero_add] at h

theorem ℓ_lin3 (u v w : Vec 4 F) (c₀ c₁ c₂ : F) :
    Q.ℓ (c₀ ^ 2 • u + c₁ ^ 2 • v + c₂ ^ 2 • w) = c₀ • Q.ℓ u + c₁ • Q.ℓ v + c₂ • Q.ℓ w := by
  rw [Q.ℓ_semi, Q.ℓ_semi, Q.ℓ_smul]

/-- The polar roots of independent covectors annihilating `a` are independent. -/
theorem ℓ_indep3 (ha : a ≠ 0) (hcf : ∀ t, PairIndependent (s.x t) (s.y t) →
      a ∈ Submodule.span F {s.x t, s.y t}) (hpol : finrank F s.polarSpan = 3)
    {u v w : Vec 4 F} (hu : dot u a = 0) (hv : dot v a = 0) (hw : dot w a = 0)
    (h : Indep3 u v w) : Indep3 (Q.ℓ u) (Q.ℓ v) (Q.ℓ w) := by
  intro c₀ c₁ c₂ hc
  have h0 := Q.ℓ_inj ha hcf hpol (φ := c₀ ^ 2 • u + c₁ ^ 2 • v + c₂ ^ 2 • w)
    (by rw [dot_lin3, hu, hv, hw]; ring) (by rw [Q.ℓ_lin3, hc])
  obtain ⟨e0, e1, e2⟩ := h _ _ _ h0
  exact ⟨pow_eq_zero_iff (by norm_num) |>.mp e0, pow_eq_zero_iff (by norm_num) |>.mp e1,
    pow_eq_zero_iff (by norm_num) |>.mp e2⟩

end SideFrame

end OctonionRank
