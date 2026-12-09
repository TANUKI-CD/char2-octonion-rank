import OctonionRank.LowerBound.CuspQuarticBridgeBuild

/-! The cuspidal normal form of the common-factor branch, conditional on the exclusion of the
coincident-scroll case `CuspCore.Coincident`. -/

namespace OctonionRank

open Module

variable (F : Type*) [Field F]

/-- The coincident-scroll case of the abstract data is impossible. -/
def CuspQuarticNoCoincidentScroll [CharP F 2] [IsAlgClosed F] : Prop :=
  ∀ D : CuspCore F, D.Coincident → False

variable {F}

/-- The bridge input of a canonical regular ten-label flat with two common factors. -/
theorem exists_bridgeIn [CharP F 2] [IsAlgClosed F]
    {d : Decomposition (zornTensor : Tensor 8 8 8 F) 18} {T : Finset (Fin 18)}
    (h : ZornRegularTenFlatCanonical d T)
    (hP : (regularTenFlatPairedData h).plusSide.CommonFactor F)
    (hM : (regularTenFlatPairedData h).minusSide.CommonFactor F) :
    Nonempty (BridgeIn (regularTenFlatPairedData h)) := by
  obtain ⟨a, b, ha, hb, hcfP, hcfM, hab, -, hker⟩ :=
    regularTenFlat_commonFactor_incidence h hP hM
  obtain ⟨QP⟩ := exists_sideFrame (regularTenFlatPairedData h)
    (regularTenFlatPairedData h).plusSide rfl ha hcfP
  obtain ⟨QM⟩ := exists_sideFrame (regularTenFlatPairedData h)
    (regularTenFlatPairedData h).minusSide rfl hb hcfM
  obtain ⟨i, hi⟩ := exists_ne_zero_coord hb
  refine ⟨⟨a, b, ha, hb, hab, hker, QP, QM, (b i)⁻¹ • Pi.single i 1, ?_, hcfP, hcfM,
    hP.1, hM.1⟩⟩
  have e : dot b ((b i)⁻¹ • (Pi.single i 1 : Vec 4 F)) = (b i)⁻¹ * dot b (Pi.single i 1) := by
    simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e, dot_single_right, inv_mul_cancel₀ hi]

/-- The cuspidal normal form, conditional on the exclusion of the coincident scroll. -/
theorem regularTenFlat_cuspidal_normal_form_of_no_coincident [CharP F 2] [IsAlgClosed F]
    (hC : CuspQuarticNoCoincidentScroll F) : RegularTenFlatCuspidalNormalForm F := by
  intro d T h hP hM
  obtain ⟨B⟩ := exists_bridgeIn h hP hM
  obtain ⟨D, hD⟩ := BridgeIn.exists_core B
  by_cases hc : D.Coincident
  · exact (hC D hc).elim
  · obtain ⟨c, κ, τ, lam, h1, h2, h3, h4⟩ := D.normal_form hc
    refine ⟨c, κ, τ, lam, h1, h2, h3, fun t k => ?_⟩
    rw [← hD]
    exact h4 t k

end OctonionRank
