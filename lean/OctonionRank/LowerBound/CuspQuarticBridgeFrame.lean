import OctonionRank.LowerBound.CuspQuarticBridgeBasis

/-! The bridge frame obtained from Claim A. -/

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

theorem pair_indep_two {p q : Vec 4 F} (h : PairIndependent p q) {c d : F}
    (hc : c • p + d • q = 0) : c = 0 ∧ d = 0 := by
  obtain ⟨i, j, hij⟩ := h
  have ei := congrFun hc i
  have ej := congrFun hc j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at ei ej
  have h1 : c * (p i * q j - p j * q i) = 0 := by linear_combination q j * ei - q i * ej
  have h2 : d * (p i * q j - p j * q i) = 0 := by linear_combination p i * ej - p j * ei
  exact ⟨(mul_eq_zero.mp h1).resolve_right hij, (mul_eq_zero.mp h2).resolve_right hij⟩

namespace BridgeIn

variable [CharP F 2] [IsAlgClosed F] {P : RegularPairedData F} (B : BridgeIn P)

theorem ν_w (ψ : Vec 4 F) : dot (B.ν ψ) B.w = 0 := by
  rw [dot_comm']; exact pair_cross_left B.w B.a ψ

/-- The Hodge partner map is injective modulo `a`. -/
theorem ν_inj {ψ : Vec 4 F} (hψ : dot ψ B.b = 0) (h0 : B.ν ψ = 0) : ∃ c : F, ψ = c • B.a := by
  by_contra hne
  push Not at hne
  have hp := pairIndependent_of_not_proportional B.ha hne
  obtain ⟨u, u', e1, e2, e3, e4⟩ := exists_dual_pair hp
  obtain ⟨v, hv⟩ := zornAltMinus_onto (wedge_isAlt u u')
  have h := hodge_partner v B.a ψ B.b B.w B.hba (by rw [dot_comm']; exact hψ) B.hbw
  change bil (zornAltMinus v) B.a ψ = bil (zornAltPlus v) B.b (B.ν ψ) at h
  rw [h0, hv, bil_wedge, dot_comm' B.a u, dot_comm' B.a u', e1, e2, e3, e4] at h
  have : bil (zornAltPlus v) B.b 0 = 0 := by simp [bil]
  rw [this] at h
  norm_num at h

/-- A third minus covector. -/
theorem exists_third {ψ₀ : Vec 4 F} (hψ₀ : dot ψ₀ B.b = 0)
    (hind : ∀ c₀ c₁ : F, c₀ • B.a + c₁ • ψ₀ = 0 → c₀ = 0 ∧ c₁ = 0) :
    ∃ ψ₃, dot ψ₃ B.b = 0 ∧ Indep3 B.a ψ₀ ψ₃ := by
  classical
  obtain ⟨j₀, hj₀⟩ := exists_ne_zero_coord B.hb
  let g : Fin 3 → Vec 4 F := fun k => perpVec B.b j₀ (j₀.succAbove k)
  have hg := perpVec_linearIndependent (a := B.b) hj₀
  by_contra h
  push Not at h
  have hspan : ∀ k, g k ∈ Submodule.span F (Set.range ![B.a, ψ₀]) := by
    intro k
    have hk := h (g k) (dot_perpVec _ _ _)
    unfold Indep3 at hk
    push Not at hk
    obtain ⟨c₀, c₁, c₂, hc, hne⟩ := hk
    have hc2 : c₂ ≠ 0 := by
      intro h2
      rw [h2, zero_smul, add_zero] at hc
      obtain ⟨e0, e1⟩ := hind _ _ hc
      exact hne e0 e1 h2
    have : g k = (-(c₀ / c₂)) • B.a + (-(c₁ / c₂)) • ψ₀ := by
      funext i
      have := congrFun hc i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
      field_simp
      linear_combination this
    rw [this]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  have hle : Submodule.span F (Set.range g) ≤ Submodule.span F (Set.range ![B.a, ψ₀]) := by
    rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; exact hspan k
  have h3 : finrank F (Submodule.span F (Set.range g)) = 3 := by
    rw [finrank_span_eq_card hg]; simp
  have h2 := finrank_range_le_card (R := F) ![B.a, ψ₀]
  rw [Fintype.card_fin] at h2
  change finrank F (Submodule.span F (Set.range ![B.a, ψ₀])) ≤ 2 at h2
  have := Submodule.finrank_mono hle
  omega

end BridgeIn

end OctonionRank

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

namespace BridgeIn

variable [CharP F 2] [IsAlgClosed F] {P : RegularPairedData F} (B : BridgeIn P)

/-- The bridge frame. -/
structure Frame where
  ψ₀ : Vec 4 F
  ψ₃ : Vec 4 F
  φA : Vec 4 F
  φB : Vec 4 F
  hψ₀ : dot ψ₀ B.b = 0
  hψ₃ : dot ψ₃ B.b = 0
  hφA : dot φA B.a = 0
  hφB : dot φB B.a = 0
  hA : B.QP.γ φA = B.QM.γ B.a
  hB : B.QP.γ φB = B.QM.γ ψ₀
  α' : F
  β' : F
  hq : B.QP.γ B.b = α' • B.QM.γ B.a + β' • B.QM.γ ψ₀
  indM : Indep3 B.a ψ₀ ψ₃
  indPg : Indep3 (B.QM.γ B.a) (B.QM.γ ψ₀) (B.QP.γ (B.ν ψ₃))

theorem exists_frame : Nonempty (Frame B) := by
  classical
  obtain ⟨ψ₀, hψ₀, hind, hBm⟩ := B.claimA
  set p₁ := B.QM.γ B.a
  set p₂ := B.QM.γ ψ₀
  set q₁ := B.QP.γ B.b
  set q₂ := B.QP.γ (B.ν ψ₀)
  have hw : wedge p₁ p₂ = wedge q₁ q₂ := by
    ext i j
    have := congrFun (congrFun hBm i) j
    simp only [Bm, Matrix.add_apply, Matrix.zero_apply] at this
    linear_combination this - wedge q₁ q₂ i j * two_eq_zero_field (F := F)
  have hp1 : p₁ ≠ 0 := fun h0 => B.ha (B.QM.γ_inj rfl B.hb B.hab h0)
  have hp : PairIndependent p₁ p₂ := by
    by_contra hnp
    obtain ⟨c, hc⟩ := proportional_of_polarPart_eq_zero hp1
      ((not_pairIndependent_iff_polarPart hp1).mp hnp)
    have hz : B.QM.γ ((1 : F) • ψ₀ + (-c) • B.a) = 0 := by
      rw [B.QM.γ_lin hψ₀ B.hab, one_smul, neg_smul, ← hc, add_neg_cancel]
    have := B.QM.γ_inj rfl B.hb (by rw [SideFrame.dot_add_smul, hψ₀, B.hab]; ring) hz
    have := hind (-c) 1 (by rw [← this]; module)
    exact one_ne_zero this.2
  have hwne : wedge q₁ q₂ ≠ 0 := by rw [← hw]; exact polarPart_ne_zero_of_pairIndependent hp
  have hq1 : q₁ ≠ 0 := by intro h0; apply hwne; ext i j; simp [h0, wedge_apply]
  have hq : PairIndependent q₁ q₂ := by
    by_contra hnq
    exact hwne ((not_pairIndependent_iff_polarPart hq1).mp hnq)
  obtain ⟨u, u', e1, e2, e3, e4⟩ := exists_dual_pair hp
  obtain ⟨z, z', f1, f2, f3, f4⟩ := exists_dual_pair hq
  have hm : ∀ y, (wedge p₁ p₂).mulVec y = (wedge q₁ q₂).mulVec y := fun y => by rw [hw]
  have ep1 : p₁ = dot q₂ u' • q₁ + dot q₁ u' • q₂ := by
    have := hm u'
    rw [wedge_mulVec, wedge_mulVec, dot_comm' p₂ u', dot_comm' p₁ u', e4, e3, one_smul, zero_smul,
      add_zero] at this
    exact this
  have ep2 : p₂ = dot q₂ u • q₁ + dot q₁ u • q₂ := by
    have := hm u
    rw [wedge_mulVec, wedge_mulVec, dot_comm' p₂ u, dot_comm' p₁ u, e2, e1, one_smul, zero_smul,
      zero_add] at this
    exact this
  have eq1 : q₁ = dot p₂ z' • p₁ + dot p₁ z' • p₂ := by
    have := (hm z').symm
    rw [wedge_mulVec, wedge_mulVec, dot_comm' q₂ z', dot_comm' q₁ z', f4, f3, one_smul, zero_smul,
      add_zero] at this
    exact this
  obtain ⟨ψ₃, hψ₃, hind3⟩ := B.exists_third hψ₀ hind
  let φA := dot q₂ u' • B.b + dot q₁ u' • B.ν ψ₀
  let φB := dot q₂ u • B.b + dot q₁ u • B.ν ψ₀
  have hφA : dot φA B.a = 0 := by rw [SideFrame.dot_add_smul, B.hba, B.ν_perp]; ring
  have hφB : dot φB B.a = 0 := by rw [SideFrame.dot_add_smul, B.hba, B.ν_perp]; ring
  have hA : B.QP.γ φA = p₁ := by rw [B.QP.γ_lin B.hba (B.ν_perp ψ₀), ep1]
  have hB : B.QP.γ φB = p₂ := by rw [B.QP.γ_lin B.hba (B.ν_perp ψ₀), ep2]
  refine ⟨⟨ψ₀, ψ₃, φA, φB, hψ₀, hψ₃, hφA, hφB, hA, hB, dot p₂ z', dot p₁ z', eq1, hind3, ?_⟩⟩
  -- independence of `p₁, p₂, γ₊ν₃`
  intro c₀ c₁ c₂ hc
  have hΦ : c₀ • φA + c₁ • φB + c₂ • B.ν ψ₃ = 0 := by
    apply B.QP.γ_inj rfl B.ha (by rw [dot_lin3, hφA, hφB, B.ν_perp]; ring)
    rw [B.QP.γ_lin3' hφA hφB (B.ν_perp ψ₃), hA, hB]; exact hc
  have hwdot := congrArg (fun φ => dot φ B.w) hΦ
  simp only [dot_lin3] at hwdot
  have hAw : dot φA B.w = dot q₂ u' := by
    rw [SideFrame.dot_add_smul, B.hbw, B.ν_w]; ring
  have hBw : dot φB B.w = dot q₂ u := by
    rw [SideFrame.dot_add_smul, B.hbw, B.ν_w]; ring
  rw [hAw, hBw, B.ν_w] at hwdot
  have hd0 : dot (0 : Vec 4 F) B.w = 0 := by simp [dot]
  rw [hd0] at hwdot
  have hw0 : c₀ * dot q₂ u' + c₁ * dot q₂ u = 0 := by linear_combination hwdot
  -- the remaining part is a Hodge partner
  have hν : B.ν ((c₀ * dot q₁ u' + c₁ * dot q₁ u) • ψ₀ + c₂ • ψ₃) = 0 := by
    rw [B.ν_lin]
    have : c₀ • φA + c₁ • φB + c₂ • B.ν ψ₃ =
        (c₀ * dot q₂ u' + c₁ * dot q₂ u) • B.b +
          ((c₀ * dot q₁ u' + c₁ * dot q₁ u) • B.ν ψ₀ + c₂ • B.ν ψ₃) := by
      simp only [φA, φB, smul_add, smul_smul, add_smul]; abel
    rw [this, hw0, zero_smul, zero_add] at hΦ
    exact hΦ
  obtain ⟨c, hcν⟩ := B.ν_inj (by rw [SideFrame.dot_add_smul, hψ₀, hψ₃]; ring) hν
  obtain ⟨-, -, hc2⟩ := hind3 (-c) (c₀ * dot q₁ u' + c₁ * dot q₁ u) c₂ (by rw [add_assoc, hcν]; simp)
  rw [hc2, zero_smul, add_zero] at hc
  obtain ⟨h0, h1⟩ := pair_indep_two hp hc
  exact ⟨h0, h1, hc2⟩

end BridgeIn

end OctonionRank
