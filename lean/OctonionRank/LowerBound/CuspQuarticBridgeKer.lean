import OctonionRank.LowerBound.CuspQuarticBridgeIn

/-! Kernels for Claim A.  The space `V_Z = {v | zornAltPlus v = a ∧ u, u · b = 0}` has
dimension at most two and contains the kernel of `X`.  A vector `v` such that `X v` kills all
pairs of diagonal roots on both sides lies in `V_Z`.  The diagonal-root images on each side
have common kernel vectors `K₊`, `K₋`, constructed in `CuspQuarticBridgeClaimA`. -/

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

namespace BridgeIn

variable [CharP F 2] [IsAlgClosed F] {P : RegularPairedData F} (B : BridgeIn P)

/-- The space `V_Z`. -/
def VZ : Submodule F (Vec 6 F) where
  carrier := {v | ∃ u, dot u B.b = 0 ∧ zornAltPlus v = wedge B.a u}
  add_mem' := by
    rintro v v' ⟨u, hu, hv⟩ ⟨u', hu', hv'⟩
    refine ⟨u + u', ?_, ?_⟩
    · have : dot (u + u') B.b = dot u B.b + dot u' B.b := by
        simp [dot, add_mul, Finset.sum_add_distrib]
      rw [this, hu, hu', add_zero]
    ext i j
    have e1 := congrFun (congrFun hv i) j
    have e2 := congrFun (congrFun hv' i) j
    simp only [wedge_apply] at e1 e2
    simp only [wedge_apply, Pi.add_apply]
    have hl : zornAltPlus (v + v') i j = zornAltPlus v i j + zornAltPlus v' i j := by
      fin_cases i <;> fin_cases j <;> simp [zornAltPlus] <;> ring
    rw [hl, e1, e2]; ring
  zero_mem' := ⟨0, by simp [dot], by ext i j; fin_cases i <;> fin_cases j <;> simp [zornAltPlus, wedge_apply]⟩
  smul_mem' := by
    rintro c v ⟨u, hu, hv⟩
    refine ⟨c • u, ?_, ?_⟩
    · simp only [dot, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
      rw [← dot, hu, mul_zero]
    · ext i j
      have e1 := congrFun (congrFun hv i) j
      simp only [wedge_apply] at e1
      simp only [wedge_apply, Pi.smul_apply, smul_eq_mul]
      have hl : zornAltPlus (c • v) i j = c * zornAltPlus v i j := by
        fin_cases i <;> fin_cases j <;> simp [zornAltPlus] <;> ring
      rw [hl, e1]; ring

theorem ker_le_VZ : LinearMap.ker P.XLin ≤ B.VZ := fun v hv => B.hker v hv

/-- `zornAltPlus` as a linear map. -/
def zornPlusL : Vec 6 F →ₗ[F] Matrix (Fin 4) (Fin 4) F where
  toFun := zornAltPlus
  map_add' v v' := by ext i j; fin_cases i <;> fin_cases j <;> simp [zornAltPlus] <;> ring
  map_smul' c v := by ext i j; fin_cases i <;> fin_cases j <;> simp [zornAltPlus] <;> ring

omit [CharP F 2] [IsAlgClosed F] in
theorem zornPlusL_injective : Function.Injective (zornPlusL (F := F)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv; exact zornAltPlus_eq_zero hv

/-- `u ↦ a ∧ u` as a linear map. -/
def wedgeL (a : Vec 4 F) : Vec 4 F →ₗ[F] Matrix (Fin 4) (Fin 4) F where
  toFun := wedge a
  map_add' u u' := by ext i j; simp [wedge_apply]; ring
  map_smul' c u := by ext i j; simp [wedge_apply]; ring

/-- `u ↦ u · b` as a linear map. -/
def dotL (b : Vec 4 F) : Vec 4 F →ₗ[F] F where
  toFun u := dot u b
  map_add' u u' := by simp [dot, add_mul, Finset.sum_add_distrib]
  map_smul' c u := by simp [dot, Finset.mul_sum, mul_assoc]

/-- `V_Z` has dimension at most two. -/
theorem finrank_VZ : finrank F B.VZ ≤ 2 := by
  set bperp := LinearMap.ker (dotL B.b)
  have hmap : B.VZ.map zornPlusL ≤ bperp.map (wedgeL B.a) := by
    rintro _ ⟨v, ⟨u, hu, hv⟩, rfl⟩
    exact ⟨u, hu, hv.symm⟩
  have h1 : finrank F (B.VZ.map zornPlusL) = finrank F B.VZ :=
    LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ zornPlusL_injective _).symm
  have hdom := LinearMap.finrank_range_add_finrank_ker ((wedgeL B.a).domRestrict bperp)
  have hker : 1 ≤ finrank F (LinearMap.ker ((wedgeL B.a).domRestrict bperp)) := by
    rw [Nat.one_le_iff_ne_zero, ne_eq, Submodule.finrank_eq_zero]
    intro h
    have hmem : (⟨B.a, B.hab⟩ : bperp) ∈ LinearMap.ker ((wedgeL B.a).domRestrict bperp) := by
      rw [LinearMap.mem_ker, LinearMap.domRestrict_apply]
      ext i j
      simp [wedgeL, wedge_apply]
      linear_combination B.a i * B.a j * (CharP.cast_eq_zero F 2 : ((2 : ℕ) : F) = 0)
    rw [h] at hmem
    exact B.ha (congrArg Subtype.val ((Submodule.mem_bot F).mp hmem))
  have hb3 : finrank F bperp ≤ 3 := by
    show finrank F (LinearMap.ker (dotL B.b)) ≤ 3
    have := LinearMap.finrank_range_add_finrank_ker (dotL B.b)
    have hr : finrank F (LinearMap.range (dotL B.b)) = 1 := by
      have hle := Submodule.finrank_le (LinearMap.range (dotL B.b))
      rw [Module.finrank_self] at hle
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h0
      · exfalso
        rw [Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h0
        obtain ⟨i, hi⟩ := exists_ne_zero_coord B.hb
        have := LinearMap.congr_fun h0 (Pi.single i 1)
        change dot (Pi.single i 1) B.b = 0 at this
        rw [dot_single_left'] at this
        exact hi this
      · exact h0
    rw [hr, Module.finrank_fin_fun] at this
    omega
  have hrange : LinearMap.range ((wedgeL B.a).domRestrict bperp) = bperp.map (wedgeL B.a) := by
    rw [LinearMap.range_domRestrict]
  rw [hrange] at hdom
  have := Submodule.finrank_mono hmap
  omega

/-- A vector whose `X`-image kills all diagonal-root pairs lies in `V_Z`. -/
theorem mem_VZ {v : Vec 6 F}
    (hP : ∀ φ φ', dot φ B.a = 0 → dot φ' B.a = 0 → bil (P.X v) (B.QP.γ φ) (B.QP.γ φ') = 0)
    (hM : ∀ ψ ψ', dot ψ B.b = 0 → dot ψ' B.b = 0 → bil (P.X v) (B.QM.γ ψ) (B.QM.γ ψ') = 0) :
    v ∈ B.VZ := by
  have sP : StarVanish B.a (zornAltPlus v) := fun φ φ' hφ hφ' => by
    rw [B.xP v hφ hφ']; exact hP φ φ' hφ hφ'
  have sM : StarVanish B.b (hodgeAlt (zornAltPlus v)) := fun ψ ψ' hψ hψ' => by
    rw [← zornAltMinus_eq_hodge, B.xM v hψ hψ']; exact hM ψ ψ' hψ hψ'
  have hmul := mulVec_eq_zero_of_hodge_star B.hb (zornAltPlus_isAlt v) sM
  obtain ⟨u, hu⟩ := (starVanish_iff B.ha (zornAltPlus_isAlt v)).mp sP
  refine ⟨u, ?_, hu⟩
  rw [hu, wedge_mulVec, B.hab, zero_smul, add_zero] at hmul
  obtain ⟨i, hi⟩ := exists_ne_zero_coord B.ha
  have := congrFun hmul i
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
  exact (mul_eq_zero.mp this).resolve_right hi

end BridgeIn

end OctonionRank
