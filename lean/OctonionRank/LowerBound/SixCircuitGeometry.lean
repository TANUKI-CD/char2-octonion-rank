import OctonionRank.LowerBound.SixLabelCircuit

namespace OctonionRank

open Module

variable {F : Type*} [Field F] [CharP F 2] [IsAlgClosed F]

omit [CharP F 2] in
theorem zorn_six_circuit_polar_zero_implies_totallySingular
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (E : Finset (Fin 18))
    (hE : ZornSixLabelCircuit d.a E)
    (hPolar : ∀ x ∈ labelKernel d.a E, ∀ y ∈ labelKernel d.a E, zornPolar x y = 0) :
    TotallySingular (labelKernel d.a E) := by
  let W := labelKernel d.a E
  obtain ⟨hCard,hRank,_⟩ := hE
  have hDim := labelKernel_finrank d.a E
  change finrank F W + finrank F (labelSpan (F := F) d.a E) = 8 at hDim
  have hDimW : finrank F W = 3 := by omega
  obtain ⟨A,hRange,hInj⟩ := exists_basis_columns W hDimW
  intro x hx
  by_contra hn
  obtain ⟨u,hu⟩ : x ∈ A.mulVecLin.range := hRange.symm ▸ hx
  have hu' : A.mulVec u = x := hu
  have hPolar' (y : Vec 8 F) (hy : y ∈ A.mulVecLin.range) (v : Vec 8 F)
      (hv : v ∈ A.mulVecLin.range) : zornPolar y v = 0 := by
    rw [hRange] at hy hv
    exact hPolar y hy v hv
  have hRestr := zorn_polarZero_nonnul_injective_restriction_lower 3 A hInj (by decide)
    hPolar' u (hu'.symm ▸ hn)
  have hSupp := restriction_rank_le_subspaceSupport d A
  rw [hRange] at hSupp
  have hLe := Finset.card_le_card (subspaceSupport_labelKernel_subset d.a E)
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ E),Finset.card_univ,Fintype.card_fin,hCard] at hLe
  change (subspaceSupport d.a W).card ≤ 12 at hLe
  omega

/-- A singular radical in the presence of a nonzero polar pairing gives a
three-dimensional frame whose norm is the product of the two hyperbolic
coordinates. -/
theorem zorn_three_with_null_radical_frame
    (W : Submodule F (Vec 8 F)) (hW : finrank F W = 3)
    (z : Vec 8 F) (hz : z ∈ W) (hz0 : z ≠ 0) (hzn : zornNorm z = 0)
    (hzr : ∀ w ∈ W, zornPolar z w = 0)
    (hNonpolar : ∃ u ∈ W, ∃ v ∈ W, zornPolar u v ≠ 0) :
    ∃ p q : Vec 8 F, p ∈ W ∧ q ∈ W ∧ zornNorm p = 0 ∧ zornNorm q = 0 ∧
      zornPolar p q = 1 ∧
      (∀ x ∈ W, ∃ a b c : F, x = a • p + b • q + c • z) ∧
      ∀ a b c : F, zornNorm (a • p + b • q + c • z) = a*b := by
  obtain ⟨u,hu,v,hv,hUV⟩ := hNonpolar
  let v₁ := (zornPolar u v)⁻¹ • v
  have hv₁ : v₁ ∈ W := W.smul_mem _ hv
  have hUV₁ : zornPolar u v₁ = 1 := by
    change zornPolar u ((zornPolar u v)⁻¹ • v) = 1
    rw [zornPolar_smul_right, inv_mul_cancel₀ hUV]
  have hTwo : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have hUU : zornPolar u u = 0 := by rw [zornPolar_self,hTwo,zero_mul]
  have hMake : ∃ p ∈ W, zornNorm p = 0 ∧ zornPolar u p = 1 := by
    let P : Polynomial F := Polynomial.C (zornNorm u) * Polynomial.X ^ 2 +
      Polynomial.X + Polynomial.C (zornNorm v₁)
    have hP : P.degree ≠ 0 := by
      intro h
      have hCoeff : P.coeff 1 = 0 := Polynomial.coeff_eq_zero_of_degree_lt (by rw [h]; decide)
      simp [P] at hCoeff
    obtain ⟨t,ht⟩ := IsAlgClosed.exists_root P hP
    let p := t • u + v₁
    have hp : p ∈ W := W.add_mem (W.smul_mem _ hu) hv₁
    have hep : zornNorm p = 0 := by
      change zornNorm (t • u + v₁) = 0
      rw [zornNorm_add,zornNorm_smul,zornPolar_smul_left,hUV₁,mul_one]
      have ht' : zornNorm u * t ^ 2 + t + zornNorm v₁ = 0 := by
        simpa [Polynomial.IsRoot,P] using ht
      linear_combination ht'
    refine ⟨p,hp,hep,?_⟩
    change zornPolar u (t • u + v₁) = 1
    rw [zornPolar_add_right,zornPolar_smul_right,hUU,mul_zero,zero_add,hUV₁]
  obtain ⟨p,hp,hpn,hup⟩ := hMake
  let q := u + (-zornNorm u) • p
  have hq : q ∈ W := W.add_mem hu (W.smul_mem _ hp)
  have hqn : zornNorm q = 0 := by
    change zornNorm (u + (-zornNorm u) • p) = 0
    rw [zornNorm_add,zornNorm_smul,hpn,zornPolar_smul_right,hup]
    ring
  have hpq : zornPolar p q = 1 := by
    change zornPolar p (u + (-zornNorm u) • p) = 1
    rw [zornPolar_add_right,zornPolar_smul_right,zornPolar_symm p u,hup,zornPolar_self,hpn]
    ring
  have hpz := (zornPolar_symm p z).trans (hzr p hp)
  have hqz := (zornPolar_symm q z).trans (hzr q hq)
  let H := pairOrthogonal W p q
  have hH : finrank F H = 1 := by
    have h := pairOrthogonal_finrank W hp hq hpn hqn hpq
    change finrank F H + 2 = finrank F W at h
    omega
  have hzH : z ∈ H := ⟨hz,hpz,hqz⟩
  have hHspan : Submodule.span F {z} = H := by
    apply Submodule.eq_of_le_of_finrank_le
    · exact Submodule.span_le.mpr (fun x hx => (Set.mem_singleton_iff.mp hx).symm ▸ hzH)
    · rw [finrank_span_singleton hz0,hH]
  refine ⟨p,q,hp,hq,hpn,hqn,hpq,?_,?_⟩
  · intro x hx
    have hn : pairOrthogonalProjection p q x ∈ H :=
      pairOrthogonalProjection_mem hp hq hx (by simp [zornPolar_self,hpn])
        (by simp [zornPolar_self,hqn]) hpq
    rw [← hHspan,Submodule.mem_span_singleton] at hn
    obtain ⟨c,hc⟩ := hn
    refine ⟨zornPolar q x,zornPolar p x,c,?_⟩
    rw [hc,pairOrthogonalProjection,neg_smul,neg_smul]
    abel
  · intro a b c
    simp only [zornNorm_add,zornNorm_smul,hpn,hqn,hzn,zornPolar_add_left,zornPolar_smul_left,
      zornPolar_smul_right,hpq,hpz,hqz]
    ring

end OctonionRank
