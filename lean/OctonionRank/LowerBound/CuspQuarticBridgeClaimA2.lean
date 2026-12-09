import OctonionRank.LowerBound.CuspQuarticBridgeClaimA

/-! Proof of Claim A. -/

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

theorem bil_wedge_kill (K m u u' : Vec 4 F) (hu : dot u K = 0) (hu' : dot u' K = 0) :
    bil (wedge K m) u u' = 0 := by
  rw [bil_wedge, hu, dot_comm' K, hu']; ring

namespace BridgeIn

variable [CharP F 2] [IsAlgClosed F] {P : RegularPairedData F} (B : BridgeIn P)

theorem fm_apply (ψ : Vec 4 F) (N : Matrix (Fin 4) (Fin 4) F) :
    B.fm ψ N = bil N (B.QM.γ B.a) (B.QM.γ ψ) + bil N (B.QP.γ B.b) (B.QP.γ (B.ν ψ)) := rfl

/-- Claim A. -/
theorem claimA : ∃ ψ₀ : Vec 4 F, dot ψ₀ B.b = 0 ∧
    (∀ c₀ c₁ : F, c₀ • B.a + c₁ • ψ₀ = 0 → c₀ = 0 ∧ c₁ = 0) ∧ B.Bm ψ₀ = 0 := by
  classical
  obtain ⟨ψ₁, ψ₂, h₁, h₂, hind⟩ := B.exists_two
  by_cases hdep : ∃ l m : F, (l ≠ 0 ∨ m ≠ 0) ∧ l • B.Bm ψ₁ + m • B.Bm ψ₂ = 0
  · obtain ⟨l, m, hlm, hB⟩ := hdep
    refine ⟨l • ψ₁ + m • ψ₂, ?_, ?_, ?_⟩
    · rw [SideFrame.dot_add_smul, h₁, h₂]; ring
    · intro c₀ c₁ h
      have := hind c₀ (c₁ * l) (c₁ * m) (by rw [← h]; module)
      refine ⟨this.1, ?_⟩
      rcases hlm with hl | hm
      · exact (mul_eq_zero.mp this.2.1).resolve_right hl
      · exact (mul_eq_zero.mp this.2.2).resolve_right hm
    · rw [B.Bm_lin h₁ h₂, hB]
  exfalso
  push Not at hdep
  -- the two Hodge functionals on the alternating matrices
  let G : Matrix (Fin 4) (Fin 4) F →ₗ[F] (Fin 2 → F) := LinearMap.pi ![B.fm ψ₁, B.fm ψ₂]
  let alt := altSubmodule F
  let Gr := G.domRestrict alt
  have hGr : ∀ N : alt, Gr N = ![B.fm ψ₁ N, B.fm ψ₂ N] := fun N => by
    funext i; fin_cases i <;> rfl
  have hrange : LinearMap.range Gr = ⊤ := by
    by_contra hne
    have hlt : finrank F (LinearMap.range Gr) < 2 := by
      have hle := Submodule.finrank_le (LinearMap.range Gr)
      rw [Module.finrank_fin_fun] at hle
      rcases hle.lt_or_eq with h | h
      · exact h
      · exact absurd (Submodule.eq_top_of_finrank_eq (by rw [h, Module.finrank_fin_fun])) hne
    obtain ⟨l, hl, hperp⟩ := exists_dot_orthogonal_vec _ hlt
    have hzero : ∀ N, IsAltMatrix N → l 0 * B.fm ψ₁ N + l 1 * B.fm ψ₂ N = 0 := by
      intro N hN
      have := hperp (Gr ⟨N, (mem_altSubmodule _).mpr hN⟩) (LinearMap.mem_range_self _ _)
      rw [hGr] at this
      simpa [dot, Fin.sum_univ_two] using this
    have hl01 : l 0 ≠ 0 ∨ l 1 ≠ 0 := by
      by_contra h; push Not at h; apply hl; funext i; fin_cases i <;> simp [h.1, h.2]
    apply hdep (l 0) (l 1) hl01
    ext k k'
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply,
      B.Bm_entry]
    exact hzero _ (wedge_isAlt _ _)
  have hker4 : finrank F (LinearMap.ker Gr) = 4 := by
    have h := LinearMap.finrank_range_add_finrank_ker Gr
    rw [hrange, finrank_top, Module.finrank_fin_fun, finrank_altSubmodule] at h
    omega
  let X' : Vec 6 F →ₗ[F] alt :=
    P.XLin.codRestrict alt (fun v => (mem_altSubmodule _).mpr (P.X_isAlt v))
  have hX'v : ∀ v, (X' v : Matrix (Fin 4) (Fin 4) F) = P.X v := fun v => rfl
  have hle : LinearMap.range X' ≤ LinearMap.ker Gr := by
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker, hGr]
    funext i; fin_cases i
    · exact B.fm_X ψ₁ h₁ v
    · exact B.fm_X ψ₂ h₂ v
  have hkerX' : LinearMap.ker X' = LinearMap.ker P.XLin := LinearMap.ker_codRestrict _ _ _
  have hrn := LinearMap.finrank_range_add_finrank_ker X'
  rw [Module.finrank_fin_fun] at hrn
  have hkle : LinearMap.ker X' ≤ B.VZ := by rw [hkerX']; exact B.ker_le_VZ
  have hVZ := B.finrank_VZ
  have hk2 := Submodule.finrank_mono hkle
  have hr4 := Submodule.finrank_mono hle
  have hrangeEq : LinearMap.range X' = LinearMap.ker Gr :=
    Submodule.eq_of_le_of_finrank_le hle (by omega)
  have hkerEq : LinearMap.ker X' = B.VZ := Submodule.eq_of_le_of_finrank_le hkle (by omega)
  -- the key: an alternating matrix killed by everything is zero
  have kill : ∀ N, IsAltMatrix N → B.fm ψ₁ N = 0 → B.fm ψ₂ N = 0 →
      (∀ φ φ', dot φ B.a = 0 → dot φ' B.a = 0 → bil N (B.QP.γ φ) (B.QP.γ φ') = 0) →
      (∀ ψ ψ', dot ψ B.b = 0 → dot ψ' B.b = 0 → bil N (B.QM.γ ψ) (B.QM.γ ψ') = 0) →
      N = 0 := by
    intro N hN f1 f2 hp hm
    have hmem : (⟨N, (mem_altSubmodule _).mpr hN⟩ : alt) ∈ LinearMap.ker Gr := by
      rw [LinearMap.mem_ker, hGr]; funext i; fin_cases i
      · exact f1
      · exact f2
    rw [← hrangeEq] at hmem
    obtain ⟨v, hv⟩ := hmem
    have hXv : P.X v = N := by rw [← hX'v, hv]
    have hvZ : v ∈ B.VZ := B.mem_VZ (by rw [hXv]; exact hp) (by rw [hXv]; exact hm)
    rw [← hkerEq, LinearMap.mem_ker] at hvZ
    rw [← hXv, ← hX'v, hvZ]; rfl
  obtain ⟨Kp, hKp, hKpk⟩ := B.QP.exists_kernel B.ha
  obtain ⟨Km, hKm, hKmk⟩ := B.QM.exists_kernel B.hb
  have fmK : ∀ ψ, dot ψ B.b = 0 → ∀ K m : Vec 4 F,
      (∀ ψ', dot ψ' B.b = 0 → dot (B.QM.γ ψ') K = 0) →
      (∀ φ', dot φ' B.a = 0 → dot (B.QP.γ φ') K = 0) → B.fm ψ (wedge K m) = 0 := by
    intro ψ hψ K m hkM hkP
    rw [fm_apply]
    rw [bil_wedge_kill K m _ _ (hkM _ B.hab) (hkM _ hψ),
      bil_wedge_kill K m _ _ (hkP _ B.hba) (hkP _ (B.ν_perp ψ)), add_zero]
  -- `K₊ ∧ K₋` vanishes
  have hN1 : wedge Kp Km = 0 := by
    apply kill _ (wedge_isAlt _ _)
    · rw [fm_apply]
      rw [wedge_comm, bil_wedge_kill Km Kp _ _ (hKmk _ B.hab) (hKmk _ h₁), wedge_comm,
        bil_wedge_kill Kp Km _ _ (hKpk _ B.hba) (hKpk _ (B.ν_perp ψ₁)), add_zero]
    · rw [fm_apply]
      rw [wedge_comm, bil_wedge_kill Km Kp _ _ (hKmk _ B.hab) (hKmk _ h₂), wedge_comm,
        bil_wedge_kill Kp Km _ _ (hKpk _ B.hba) (hKpk _ (B.ν_perp ψ₂)), add_zero]
    · intro φ φ' hφ hφ'; exact bil_wedge_kill Kp Km _ _ (hKpk _ hφ) (hKpk _ hφ')
    · intro ψ ψ' hψ hψ'
      rw [wedge_comm]; exact bil_wedge_kill Km Kp _ _ (hKmk _ hψ) (hKmk _ hψ')
  obtain ⟨c, hc⟩ := proportional_of_polarPart_eq_zero hKp hN1
  have hc0 : c ≠ 0 := by rintro rfl; apply hKm; rw [hc, zero_smul]
  have hKpm : ∀ ψ, dot ψ B.b = 0 → dot (B.QM.γ ψ) Kp = 0 := by
    intro ψ hψ
    have h := hKmk ψ hψ
    rw [hc] at h
    have : dot (B.QM.γ ψ) (c • Kp) = c * dot (B.QM.γ ψ) Kp := by
      simp [dot, Finset.mul_sum, mul_left_comm]
    rw [this] at h
    exact (mul_eq_zero.mp h).resolve_left hc0
  obtain ⟨m, hm⟩ := exists_pairIndependent_right hKp
  apply polarPart_ne_zero_of_pairIndependent hm
  change wedge Kp m = 0
  apply kill _ (wedge_isAlt _ _) (fmK ψ₁ h₁ Kp m hKpm hKpk) (fmK ψ₂ h₂ Kp m hKpm hKpk)
  · intro φ φ' hφ hφ'; exact bil_wedge_kill Kp m _ _ (hKpk _ hφ) (hKpk _ hφ')
  · intro ψ ψ' hψ hψ'; exact bil_wedge_kill Kp m _ _ (hKpm _ hψ) (hKpm _ hψ')

end BridgeIn

end OctonionRank
