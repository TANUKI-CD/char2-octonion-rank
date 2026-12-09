import OctonionRank.LowerBound.FiveCircuitResidue

/-! For a five-circuit annihilator with a nonsingular radical, at most three central labels are impossible.

If the polar radical `R` of the annihilator `W` contains a vector of nonzero norm, its null
vectors form a line `⟨x₀⟩`. Central labels are the local labels vanishing at `x₀`. With at most
three of them the cleared radical Schur count of the four-circuit modules, applied on `W` or on
the hyperplane of one central label (whose inactive labels fall into two classes with
cancelling residues), gives a contradiction. -/

namespace OctonionRank

open Module

set_option linter.unusedSectionVars false

variable {F : Type*} [Field F]

/-- Local maps are injective and surjective once a regular vector lies in the subspace. -/
theorem local_kernels_bot_of_regular (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (L : Finset (Fin 18)) (y : Vec 8 F) (hy : ∀ i ∉ L, dot (d.a i) y = 0)
    (hN : zornNorm y ≠ 0) : labelKernel d.b L = ⊥ ∧ labelKernel d.c L = ⊥ := by
  obtain ⟨hB, hC⟩ := zorn_local_maps_bijective d L y hy hN
  refine ⟨by rw [← conicTermInput_ker]; exact LinearMap.ker_eq_bot.mpr hB, ?_⟩
  rw [eq_bot_iff]
  intro z hz
  rw [Submodule.mem_bot]
  funext m
  obtain ⟨t, ht⟩ := hC (Pi.single m 1)
  have h := congrArg (fun w => dot w z) ht
  simp only [conicTermOutput_apply, fiveCircuit_dot_sum_left] at h
  rw [Finset.sum_eq_zero (fun i _ => by
    rw [(mem_labelKernel _ _ _).mp hz i.1 i.2, mul_zero])] at h
  have hs : dot (Pi.single m 1 : Vec 8 F) z = z m := by simp [dot, Pi.single_apply]
  rw [← hs, ← h]
  rfl

variable [CharP F 2] [IsAlgClosed F]

namespace FiveFrame

variable {d : Decomposition (zornTensor : Tensor 8 8 8 F) 18} {E : Finset (Fin 18)}
  {u v : Vec 8 F}

/-- With a nonsingular radical, the radical contains a nonzero null vector. -/
theorem null_radical_exists (fr : FiveFrame d E u v)
    (hNS : ∃ r ∈ pairOrthogonal (labelKernel d.a E) u v, zornNorm r ≠ 0) :
    ∃ x₀ ∈ pairOrthogonal (labelKernel d.a E) u v, x₀ ≠ 0 ∧ zornNorm x₀ = 0 := by
  obtain ⟨r₁, hr₁, r₂, hr₂, hr₁0, hsep⟩ := fr.radical_pair
  have hpol : zornPolar r₁ r₂ = 0 := fr.rad r₁ hr₁ r₂ (fr.radical_le hr₂)
  by_cases h1 : zornNorm r₁ = 0
  · exact ⟨r₁, hr₁, hr₁0, h1⟩
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (zornNorm r₂) (n := 2) (by norm_num)
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (zornNorm r₁) (n := 2) (by norm_num)
  have hb0 : b ≠ 0 := by rintro rfl; apply h1; rw [← hb]; ring
  refine ⟨a • r₁ + b • r₂, Submodule.add_mem _ (Submodule.smul_mem _ _ hr₁)
    (Submodule.smul_mem _ _ hr₂), ?_, ?_⟩
  · intro h0
    apply hsep (-(a / b))
    have : b • r₂ = -(a • r₁) := eq_neg_of_add_eq_zero_right h0
    calc r₂ = b⁻¹ • (b • r₂) := by rw [smul_smul, inv_mul_cancel₀ hb0, one_smul]
      _ = -(a / b) • r₁ := by rw [this, smul_neg, smul_smul, neg_smul, div_eq_inv_mul]
  · have hTwo : (2 : F) = 0 := CharP.cast_eq_zero F 2
    rw [zornNorm_add, zornNorm_smul, zornNorm_smul, zornPolar_smul_left, zornPolar_smul_right,
      hpol, ← ha, ← hb]
    linear_combination (a ^ 2 * b ^ 2) * hTwo

/-- A local label vanishing on `T_u` contradicts a nonsingular radical. -/
theorem half_nonsingular_impossible (fr : FiveFrame d E u v)
    (hNS : ∃ r ∈ pairOrthogonal (labelKernel d.a E) u v, zornNorm r ≠ 0)
    (t : Fin 18) (htE : t ∉ E)
    (ht : ∀ w ∈ polarOrthogonalIn (labelKernel d.a E) u, dot (d.a t) w = 0) : False := by
  obtain ⟨r, hr, hrN⟩ := hNS
  set T := polarOrthogonalIn (labelKernel d.a E) u
  have hPolar : ∀ w ∈ T, ∀ w' ∈ T, zornPolar w w' = 0 := by
    intro w hw w' hw'
    have h1 : zornPolar u w = 0 := hw.2
    have h2 : zornPolar u w' = 0 := hw'.2
    rw [fr.polar_eq hw.1 hw'.1, h1, h2]; ring
  have hrT : r ∈ T := ⟨hr.1, hr.2.1⟩
  have hLow := four_circuit_polar_zero_nonnull_support_lower d T (by rw [fr.half_dim]; norm_num)
    hPolar r hrT hrN
  rw [fr.half_dim] at hLow
  have hSub : subspaceSupport d.a T ⊆ (Finset.univ \ E).erase t := by
    intro i hi
    obtain ⟨w, hw, hne⟩ := (mem_subspaceSupport _ _ _).mp hi
    have hiW : i ∈ subspaceSupport d.a (labelKernel d.a E) :=
      (mem_subspaceSupport _ _ _).mpr ⟨w, hw.1, hne⟩
    rw [fr.supp] at hiW
    refine Finset.mem_erase.mpr ⟨?_, hiW⟩
    rintro rfl; exact hne (ht w hw)
  have := Finset.card_le_card hSub
  rw [Finset.card_erase_of_mem (by simpa using htE), fr.local_card] at this
  omega

/-- With a nonsingular radical, no local label vanishes on the radical. -/
theorem label_nonzero_on_radical (fr : FiveFrame d E u v)
    (hNS : ∃ r ∈ pairOrthogonal (labelKernel d.a E) u v, zornNorm r ≠ 0)
    (t : Fin 18) (htE : t ∉ E) :
    ∃ r ∈ pairOrthogonal (labelKernel d.a E) u v, dot (d.a t) r ≠ 0 := by
  by_contra! ht
  rcases fr.radical_label_half t htE ht with hu | hv
  · exact fr.half_nonsingular_impossible hNS t htE (fr.vanish_half t ht hu)
  · have hNS' : ∃ r ∈ pairOrthogonal (labelKernel d.a E) v u, zornNorm r ≠ 0 := by
      rw [pairOrthogonal_comm]; exact hNS
    exact fr.swap.half_nonsingular_impossible hNS' t htE
      (fr.swap.vanish_half t (by rw [pairOrthogonal_comm]; exact ht) hv)

end FiveFrame

end OctonionRank
