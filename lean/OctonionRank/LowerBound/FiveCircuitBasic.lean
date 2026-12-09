import OctonionRank.LowerBound.FiveCircuitRadicalC
import OctonionRank.LowerBound.FourCircuitGeometry
import OctonionRank.LowerBound.HyperbolicFrames

/-! Basic structure of the annihilator of a five-label dependence in the first mode.

`W = labelKernel d.a E` has dimension four and exactly the thirteen labels outside `E`. It is
neither polar regular nor polar zero, so it splits as a hyperbolic null pair `u,v` plus the
two-dimensional polar radical `R = pairOrthogonal W u v`. -/

namespace OctonionRank

open Module

set_option linter.unusedSectionVars false

variable {F : Type*} [Field F] [CharP F 2] [IsAlgClosed F]

/-- Five first coefficient vectors that are dependent span four dimensions, their annihilator
has dimension four, and exactly the thirteen other labels are active on it. -/
theorem five_circuit_annihilator_basic
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (E : Finset (Fin 18))
    (hE : E.card = 5) (hDep : finrank F (labelSpan (F := F) d.a E) ≠ 5) :
    finrank F (labelSpan (F := F) d.a E) = 4 ∧ finrank F (labelKernel d.a E) = 4 ∧
      subspaceSupport d.a (labelKernel d.a E) = Finset.univ \ E := by
  have hLe := four_circuit_finrank_labelSpan_le_card d.a E
  have hDim := labelKernel_finrank d.a E
  have hSub := subspaceSupport_labelKernel_subset d.a E
  have hCard : (Finset.univ \ E).card = 13 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hE]
  have hSubCard := Finset.card_le_card hSub
  have hW4 : finrank F (labelKernel d.a E) = 4 := by
    by_contra hne
    have h5 : 5 ≤ finrank F (labelKernel d.a E) := by omega
    have := four_circuit_five_space_support_lower d _ h5
    omega
  refine ⟨by omega, hW4, ?_⟩
  apply Finset.eq_of_subset_of_card_le hSub
  have := four_circuit_four_space_support_lower d _ hW4.ge
  omega

theorem zornPolar_self_eq_zero (x : Vec 8 F) : zornPolar x x = 0 := by
  have hTwo : (2 : F) = 0 := CharP.cast_eq_zero F 2
  rw [zornPolar_self, hTwo, zero_mul]

omit [CharP F 2] [IsAlgClosed F] in
@[simp] theorem zornPolar_zero_left' (y : Vec 8 F) : zornPolar 0 y = 0 := by simp [zornPolar]

omit [CharP F 2] [IsAlgClosed F] in
@[simp] theorem zornPolar_zero_right' (y : Vec 8 F) : zornPolar y 0 = 0 := by simp [zornPolar]

/-- Decomposition of a vector of `W` along the hyperbolic pair and the radical. -/
theorem pair_decomposition {W : Submodule F (Vec 8 F)} {u v w : Vec 8 F}
    (hu : u ∈ W) (hv : v ∈ W) (hw : w ∈ W) (huv : zornPolar u v = 1) :
    pairOrthogonalProjection u v w ∈ pairOrthogonal W u v ∧
      w = pairOrthogonalProjection u v w + zornPolar v w • u + zornPolar u w • v := by
  refine ⟨pairOrthogonalProjection_mem hu hv hw (zornPolar_self_eq_zero u)
    (zornPolar_self_eq_zero v) huv, ?_⟩
  simp only [pairOrthogonalProjection, neg_smul]
  abel

/-- **Polar rank two.** The annihilator of a five-label dependence contains a hyperbolic null
pair whose orthogonal complement in it is polar zero, two-dimensional, and orthogonal to all of
it. -/
theorem five_circuit_polar_rank_two (h13 : ZornNoThirteenLabelSingularFour F)
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (E : Finset (Fin 18))
    (hE : E.card = 5) (hDep : finrank F (labelSpan (F := F) d.a E) ≠ 5) :
    ∃ u ∈ labelKernel d.a E, ∃ v ∈ labelKernel d.a E,
      zornNorm u = 0 ∧ zornNorm v = 0 ∧ zornPolar u v = 1 ∧
      finrank F (pairOrthogonal (labelKernel d.a E) u v) = 2 ∧
      ∀ r ∈ pairOrthogonal (labelKernel d.a E) u v, ∀ w ∈ labelKernel d.a E,
        zornPolar r w = 0 := by
  obtain ⟨_, hW4, hSupp⟩ := five_circuit_annihilator_basic d E hE hDep
  set W := labelKernel d.a E
  have hCard : (subspaceSupport d.a W).card = 13 := by
    rw [hSupp, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, hE]
  -- `W` is not polar zero
  obtain ⟨e, he, f, hf, hef⟩ : ∃ e ∈ W, ∃ f ∈ W, zornPolar e f ≠ 0 := by
    by_contra! hZero
    by_cases hT : TotallySingular W
    · have := four_circuit_singular_four_support_lower h13 d W hW4 hT
      omega
    · obtain ⟨x, hx, hn⟩ : ∃ x ∈ W, zornNorm x ≠ 0 := by
        by_contra! hc
        exact hT hc
      have := four_circuit_polar_zero_nonnull_support_lower d W (by omega) hZero x hx hn
      omega
  obtain ⟨u, hu, v, hv, hu0, hv0, huv⟩ := four_circuit_exists_null_pair he hf hef
  set R := pairOrthogonal W u v
  have hR2 : finrank F R = 2 := by
    have := pairOrthogonal_finrank W hu hv hu0 hv0 huv
    rw [hW4] at this
    change finrank F R + 2 = 4 at this
    omega
  have hvu : zornPolar v u = 1 := by rwa [zornPolar_symm]
  -- the radical part is polar zero, else `W` would be polar regular
  have hRzero : ∀ r ∈ R, ∀ r' ∈ R, zornPolar r r' = 0 := by
    by_contra! hNon
    obtain ⟨r₁, hr₁, r₂, hr₂, h12⟩ := hNon
    apply absurd (zorn_regular_four_space_support_lower d W hW4 ?_)
    · omega
    intro x hx hx0
    obtain ⟨hxR, hxe⟩ := pair_decomposition hu hv hx huv
    by_cases hb : zornPolar u x = 0
    · by_cases ha : zornPolar v x = 0
      · -- `x` lies in `R`
        set r := pairOrthogonalProjection u v x
        have hxr : x = r := by rw [hxe, ha, hb, zero_smul, zero_smul, add_zero, add_zero]
        have hr₁W := ((mem_pairOrthogonal _ _ _ _).mp hr₁).1
        have hr₂W := ((mem_pairOrthogonal _ _ _ _).mp hr₂).1
        by_cases h1 : zornPolar x r₁ = 0
        · by_cases h2 : zornPolar x r₂ = 0
          · -- then `x` is orthogonal to `R`, `u`, `v`, hence to `R ⊕ ⟨u,v⟩ = W ∋ r₁, r₂`;
            -- write `r₁, r₂` in a basis of `R` containing `x`
            exfalso
            have hInd : LinearIndependent F ![r₁, r₂] := by
              rw [LinearIndependent.pair_iff]
              intro s t hst
              have e1 := congrArg (fun y => zornPolar y r₂) hst
              have e2 := congrArg (fun y => zornPolar r₁ y) hst
              simp only [zornPolar_add_left, zornPolar_smul_left, zornPolar_self_eq_zero,
                mul_zero, add_zero, zornPolar_zero_left'] at e1
              simp only [zornPolar_add_right, zornPolar_smul_right, zornPolar_self_eq_zero,
                mul_zero, zero_add, zornPolar_zero_right'] at e2
              exact ⟨(mul_eq_zero.mp e1).resolve_right h12, (mul_eq_zero.mp e2).resolve_right h12⟩
            have hSpan : Submodule.span F (Set.range ![r₁, r₂]) = R := by
              apply Submodule.eq_of_le_of_finrank_le
              · rw [Submodule.span_le]
                rintro _ ⟨i, rfl⟩
                fin_cases i
                · exact hr₁
                · exact hr₂
              · rw [finrank_span_eq_card hInd, Fintype.card_fin, hR2]
            have hxR' : x ∈ Submodule.span F (Set.range ![r₁, r₂]) := by
              rw [hSpan, hxr]; exact hxR
            rw [Submodule.mem_span_range_iff_exists_fun] at hxR'
            obtain ⟨c, hc⟩ := hxR'
            simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hc
            have e1 : zornPolar x r₂ = c 0 * zornPolar r₁ r₂ := by
              rw [← hc, zornPolar_add_left, zornPolar_smul_left, zornPolar_smul_left,
                zornPolar_self_eq_zero, mul_zero, add_zero]
            have e2 : zornPolar x r₁ = c 1 * zornPolar r₁ r₂ := by
              rw [← hc, zornPolar_add_left, zornPolar_smul_left, zornPolar_smul_left,
                zornPolar_self_eq_zero, mul_zero, zero_add, zornPolar_symm r₂ r₁]
            have hc0 : c 0 = 0 := (mul_eq_zero.mp (e1.symm.trans h2)).resolve_right h12
            have hc1 : c 1 = 0 := (mul_eq_zero.mp (e2.symm.trans h1)).resolve_right h12
            apply hx0
            rw [← hc, hc0, hc1, zero_smul, zero_smul, add_zero]
          · exact ⟨(zornPolar x r₂)⁻¹ • r₂, W.smul_mem _ hr₂W, by
              rw [zornPolar_smul_right, inv_mul_cancel₀ h2]⟩
        · exact ⟨(zornPolar x r₁)⁻¹ • r₁, W.smul_mem _ hr₁W, by
            rw [zornPolar_smul_right, inv_mul_cancel₀ h1]⟩
      · refine ⟨(zornPolar v x)⁻¹ • v, W.smul_mem _ hv, ?_⟩
        rw [zornPolar_smul_right, zornPolar_symm x v, inv_mul_cancel₀ ha]
    · refine ⟨(zornPolar u x)⁻¹ • u, W.smul_mem _ hu, ?_⟩
      rw [zornPolar_smul_right, zornPolar_symm x u, inv_mul_cancel₀ hb]
  refine ⟨u, hu, v, hv, hu0, hv0, huv, hR2, ?_⟩
  intro r hr w hw
  obtain ⟨hwR, hwe⟩ := pair_decomposition hu hv hw huv
  have hru := ((mem_pairOrthogonal _ _ _ _).mp hr).2.1
  have hrv := ((mem_pairOrthogonal _ _ _ _).mp hr).2.2
  rw [hwe, zornPolar_add_right, zornPolar_add_right, zornPolar_smul_right, zornPolar_smul_right,
    hRzero r hr _ hwR, zornPolar_symm r u, hru, zornPolar_symm r v, hrv]
  ring

end OctonionRank
