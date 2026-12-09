import OctonionRank.LowerBound.FourCircuitRadicalObstructions
import OctonionRank.LowerBound.SmallCircuitCapacity
import OctonionRank.LowerBound.SingularThreeGaleConciseness
import OctonionRank.Statements.ExclusionStatements

/-! Linear algebra of the annihilator of a four-label circuit. For a circuit `S` of first
coefficients, `W` is its annihilator and `R` the span of the polar duals of its normals.
`R` is a three-dimensional polar-zero subspace of `W` orthogonal to all of `W`. We record the
support bounds used afterwards, the exact dimensions of the annihilators of the circuit with
up to three further labels, and the hyperbolic structure of `W` modulo `R`. -/

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

/-- A polar-zero subspace has dimension at most four. -/
theorem four_circuit_polar_zero_finrank_le_four {U : Submodule F (Vec 8 F)}
    (hU : ∀ x ∈ U, ∀ y ∈ U, zornPolar x y = 0) : finrank F U ≤ 4 := by
  have hin : U ≤ (zornPolarForm (R := F)).orthogonal U := by
    intro x hx
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro y hy
    change zornPolar y x = 0
    exact hU y hy x hx
  have hle := Submodule.finrank_mono hin
  rw [LinearMap.BilinForm.finrank_orthogonal zornPolarForm_nondegenerate,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hle
  omega

/-- A subspace containing two vectors with nonzero polar pairing contains a hyperbolic
null pair. -/
theorem four_circuit_exists_null_pair [CharP F 2] [IsAlgClosed F] {V : Submodule F (Vec 8 F)}
    {e f : Vec 8 F} (he : e ∈ V) (hf : f ∈ V) (hef : zornPolar e f ≠ 0) :
    ∃ u ∈ V, ∃ v ∈ V, zornNorm u = 0 ∧ zornNorm v = 0 ∧ zornPolar u v = 1 := by
  have hTwo : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have hAlt (x : Vec 8 F) : zornPolar x x = 0 := by rw [zornPolar_self,hTwo,zero_mul]
  obtain ⟨f',hf',hef'⟩ : ∃ f' ∈ V, zornPolar e f' = 1 :=
    ⟨(zornPolar e f)⁻¹ • f,V.smul_mem _ hf,by rw [zornPolar_smul_right,inv_mul_cancel₀ hef]⟩
  have hNull : ∃ u ∈ V, ∃ z ∈ V, zornNorm u = 0 ∧ zornPolar u z = 1 := by
    by_cases hN : zornNorm e = 0
    · exact ⟨e,he,f',hf',hN,hef'⟩
    · let p : Polynomial F := Polynomial.C (zornNorm f') + Polynomial.X +
        Polynomial.C (zornNorm e) * Polynomial.X ^ 2
      have hcoeff : p.coeff 2 = zornNorm e := by
        simp [p, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          Polynomial.coeff_X]
      have hp : p.degree ≠ 0 := by
        intro hd
        have hz : p.coeff 2 = 0 := Polynomial.coeff_eq_zero_of_degree_lt (by rw [hd]; decide)
        exact hN (hcoeff.symm.trans hz)
      obtain ⟨t, ht⟩ := IsAlgClosed.exists_root p hp
      have ht' : zornNorm f' + t + zornNorm e * t ^ 2 = 0 := by
        simpa [Polynomial.IsRoot, p] using ht
      refine ⟨f' + t • e, V.add_mem hf' (V.smul_mem t he), e, he, ?_, ?_⟩
      · rw [zornNorm_add, zornNorm_smul, zornPolar_smul_right, zornPolar_symm f' e, hef', mul_one]
        simpa only [add_right_comm (zornNorm f'), mul_comm (zornNorm e)] using ht'
      · rw [zornPolar_add_left,zornPolar_smul_left,hAlt,mul_zero,add_zero,zornPolar_symm,hef']
  obtain ⟨u,hu,z,hz,huN,huz⟩ := hNull
  refine ⟨u,hu,z + (-zornNorm z) • u,V.add_mem hz (V.smul_mem _ hu),huN,?_,?_⟩
  · rw [zornNorm_add,zornNorm_smul,zornPolar_smul_right,zornPolar_symm z u,huN,huz]
    ring
  · rw [zornPolar_add_right,zornPolar_smul_right,hAlt,huz]
    ring

section Support

variable [CharP F 2] [IsAlgClosed F]

omit [CharP F 2] in
/-- A polar-zero restriction containing a nonnull input has support at least its dimension
plus ten. -/
theorem four_circuit_polar_zero_nonnull_support_lower {r : ℕ}
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) r) (U : Submodule F (Vec 8 F))
    (hd : 2 ≤ finrank F U) (hPolar : ∀ x ∈ U, ∀ y ∈ U, zornPolar x y = 0)
    (x : Vec 8 F) (hx : x ∈ U) (hn : zornNorm x ≠ 0) :
    finrank F U + 10 ≤ (subspaceSupport d.a U).card := by
  obtain ⟨A, hA, hInj⟩ := exists_basis_columns U rfl
  obtain ⟨y, hy⟩ : x ∈ A.mulVecLin.range := by rwa [hA]
  have hyq : zornNorm (A.mulVec y) ≠ 0 := by
    rw [← Matrix.mulVecLin_apply, hy]
    exact hn
  have hP : ∀ x ∈ A.mulVecLin.range, ∀ y ∈ A.mulVecLin.range, zornPolar x y = 0 := by
    rw [hA]
    exact hPolar
  have h := (zorn_polarZero_nonnul_injective_restriction_lower _ A hInj hd hP y hyq).trans
    (restriction_rank_le_subspaceSupport d A)
  rwa [hA] at h

/-- Under the twelve-label hypothesis, every restriction of dimension at least three has
support at least twelve. -/
theorem four_circuit_three_space_support_lower (h12 : ZornSingularThreeUsesTwelve F)
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (U : Submodule F (Vec 8 F)) (hd : 3 ≤ finrank F U) : 12 ≤ (subspaceSupport d.a U).card := by
  by_cases hT : TotallySingular U
  · have h4 := totallySingular_finrank_le_four hT
    rcases (show finrank F U = 3 ∨ finrank F U = 4 by omega) with h | h
    · exact h12 d U h hT
    · have := zorn_singular_four_subspace_support_lower d U h hT
      omega
  · obtain ⟨x, hx, hn⟩ : ∃ x ∈ U, zornNorm x ≠ 0 := by
      by_contra! hc
      exact hT hc
    have := zorn_nonnul_subspace_support_lower d U hd x hx hn
    omega

/-- Every restriction of dimension at least four has support at least thirteen. -/
theorem four_circuit_four_space_support_lower
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (U : Submodule F (Vec 8 F)) (hd : 4 ≤ finrank F U) : 13 ≤ (subspaceSupport d.a U).card := by
  by_cases hT : TotallySingular U
  · have h4 := totallySingular_finrank_le_four hT
    exact zorn_singular_four_subspace_support_lower d U (by omega) hT
  · obtain ⟨x, hx, hn⟩ : ∃ x ∈ U, zornNorm x ≠ 0 := by
      by_contra! hc
      exact hT hc
    have := zorn_nonnul_subspace_support_lower d U (by omega) x hx hn
    omega

omit [IsAlgClosed F] in
/-- Under the thirteen-label hypothesis, a totally singular four-space has support at least
fourteen. -/
theorem four_circuit_singular_four_support_lower (h13 : ZornNoThirteenLabelSingularFour F)
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (U : Submodule F (Vec 8 F)) (hd : finrank F U = 4) (hT : TotallySingular U) :
    14 ≤ (subspaceSupport d.a U).card := by
  have h := zorn_singular_four_subspace_support_lower d U hd hT
  have h' := h13 d U hd hT
  omega

omit [CharP F 2] in
/-- Every restriction of dimension at least five has support at least fourteen. -/
theorem four_circuit_five_space_support_lower
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (U : Submodule F (Vec 8 F)) (hd : 5 ≤ finrank F U) : 14 ≤ (subspaceSupport d.a U).card := by
  by_cases hT : TotallySingular U
  · have h4 := totallySingular_finrank_le_four hT
    omega
  · obtain ⟨x, hx, hn⟩ : ∃ x ∈ U, zornNorm x ≠ 0 := by
      by_contra! hc
      exact hT hc
    have := zorn_nonnul_subspace_support_lower d U (by omega) x hx hn
    omega

end Support

omit [Field F] in
/-- The rank of a label span is at most the number of labels. -/
theorem four_circuit_finrank_labelSpan_le_card [Field F] {ι : Type*} (v : ι → Vec 8 F)
    (S : Finset ι) : finrank F (labelSpan (F := F) v S) ≤ S.card := by
  classical
  have h := finrank_span_finset_le_card (R := F) (S.image v)
  rw [Finset.coe_image] at h
  exact h.trans Finset.card_image_le

omit [Field F] in
/-- Adding labels raises the rank of a label span by at most their number. -/
theorem four_circuit_finrank_labelSpan_union_le [Field F] {ι : Type*} [DecidableEq ι]
    (v : ι → Vec 8 F) (S T : Finset ι) :
    finrank F (labelSpan (F := F) v (S ∪ T)) ≤
      finrank F (labelSpan (F := F) v S) + T.card := by
  have hU : labelSpan (F := F) v (S ∪ T) = labelSpan v S ⊔ labelSpan v T := by
    rw [labelSpan,labelSpan,labelSpan,Finset.coe_union,Set.image_union,Submodule.span_union]
  rw [hU]
  exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans
    (Nat.add_le_add_left (four_circuit_finrank_labelSpan_le_card v T) _)

/-- The support of a label annihilator avoids the labels. -/
theorem four_circuit_labelKernel_support_subset
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (S : Finset (Fin 18)) :
    subspaceSupport d.a (labelKernel d.a S) ⊆ Finset.univ \ S :=
  subspaceSupport_labelKernel_subset d.a S

section Circuit

variable [CharP F 2] [IsAlgClosed F]

/-- Four first coefficient vectors of rank at most three have rank exactly three. -/
theorem four_circuit_rank_eq_three
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (S : Finset (Fin 18))
    (hS : S.card = 4) (hRank : finrank F (labelSpan (F := F) d.a S) ≤ 3) :
    finrank F (labelSpan (F := F) d.a S) = 3 := by
  obtain ⟨T,hTS,hT⟩ := Finset.exists_subset_card_eq (show 3 ≤ S.card by omega)
  have hInd := zorn_first_labels_through_three_independent d T (by omega)
  have hT3 := (linearIndependent_labelSpan_card d.a T).mp hInd
  have hMono := Submodule.finrank_mono (labelSpan_mono (F := F) d.a hTS)
  omega

omit [CharP F 2] in
/-- The annihilator of a four-label circuit is five-dimensional and is supported on exactly
the fourteen other labels. -/
theorem four_circuit_annihilator_support
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (S : Finset (Fin 18))
    (hS : S.card = 4) (hRank : finrank F (labelSpan (F := F) d.a S) = 3) :
    finrank F (labelKernel d.a S) = 5 ∧
      subspaceSupport d.a (labelKernel d.a S) = Finset.univ \ S := by
  have hDim := labelKernel_finrank d.a S
  refine ⟨by omega,?_⟩
  apply Finset.eq_of_subset_of_card_le (four_circuit_labelKernel_support_subset d S)
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ S),Finset.card_univ,Fintype.card_fin,hS]
  exact four_circuit_five_space_support_lower d _ (by omega)

/-- Adding up to three further labels to a four-label circuit lowers the dimension of the
annihilator by exactly their number. -/
theorem four_circuit_extended_annihilator_finrank (h12 : ZornSingularThreeUsesTwelve F)
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (S T : Finset (Fin 18))
    (hS : S.card = 4) (hRank : finrank F (labelSpan (F := F) d.a S) = 3)
    (hDis : Disjoint S T) (hT : T.card ≤ 3) :
    finrank F (labelKernel d.a (S ∪ T)) + T.card = 5 := by
  classical
  obtain ⟨hW,hSupp⟩ := four_circuit_annihilator_support d S hS hRank
  have hDim := labelKernel_finrank d.a (S ∪ T)
  have hUp := four_circuit_finrank_labelSpan_union_le d.a S T
  have hSub := four_circuit_labelKernel_support_subset d (S ∪ T)
  have hCardST : (S ∪ T).card = 4 + T.card := by
    rw [Finset.card_union_of_disjoint hDis,hS]
  have hCard := Finset.card_le_card hSub
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,
    hCardST] at hCard
  by_contra hne
  have hBig : 6 ≤ finrank F (labelKernel d.a (S ∪ T)) + T.card := by omega
  rcases (show T.card = 0 ∨ T.card = 1 ∨ T.card = 2 ∨ T.card = 3 by omega) with h | h | h | h
  · have hMono := Submodule.finrank_mono (labelSpan_mono (F := F) d.a
      (Finset.subset_union_left : S ⊆ S ∪ T))
    omega
  · obtain ⟨t,rfl⟩ := Finset.card_eq_one.mp h
    have hLe : labelKernel d.a (S ∪ {t}) ≤ labelKernel d.a S := by
      intro x hx
      exact (mem_labelKernel _ _ _).mpr fun i hi =>
        (mem_labelKernel _ _ _).mp hx i (Finset.mem_union_left _ hi)
    have hEq : labelKernel d.a (S ∪ {t}) = labelKernel d.a S :=
      Submodule.eq_of_le_of_finrank_le hLe (by omega)
    have htS : t ∉ S := fun ht => Finset.disjoint_left.mp hDis ht (Finset.mem_singleton_self t)
    have htW : t ∈ subspaceSupport d.a (labelKernel d.a S) := by
      rw [hSupp]
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,htS⟩
    obtain ⟨x,hx,hn⟩ := (mem_subspaceSupport _ _ _).mp htW
    rw [← hEq] at hx
    exact hn ((mem_labelKernel _ _ _).mp hx t (Finset.mem_union_right _ (Finset.mem_singleton_self t)))
  · have h13' := four_circuit_four_space_support_lower d (labelKernel d.a (S ∪ T)) (by omega)
    omega
  · have h12' := four_circuit_three_space_support_lower h12 d (labelKernel d.a (S ∪ T)) (by omega)
    omega

/-- With one or two further labels, the annihilator is supported on exactly the remaining
labels. -/
theorem four_circuit_extended_annihilator_support (h12 : ZornSingularThreeUsesTwelve F)
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (S T : Finset (Fin 18))
    (hS : S.card = 4) (hRank : finrank F (labelSpan (F := F) d.a S) = 3)
    (hDis : Disjoint S T) (hT : T.card = 1 ∨ T.card = 2) :
    subspaceSupport d.a (labelKernel d.a (S ∪ T)) = Finset.univ \ (S ∪ T) := by
  classical
  have hDim := four_circuit_extended_annihilator_finrank h12 d S T hS hRank hDis (by omega)
  apply Finset.eq_of_subset_of_card_le (four_circuit_labelKernel_support_subset d (S ∪ T))
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,
    Finset.card_union_of_disjoint hDis,hS]
  rcases hT with h | h
  · have := four_circuit_four_space_support_lower d (labelKernel d.a (S ∪ T)) (by omega)
    omega
  · have := four_circuit_three_space_support_lower h12 d (labelKernel d.a (S ∪ T)) (by omega)
    omega

/-- The polar duals of the circuit normals span a three-dimensional polar-zero subspace of the
annihilator, orthogonal to the whole annihilator. -/
theorem four_circuit_radical
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (S : Finset (Fin 18))
    (hS : S.card = 4) (hRank : finrank F (labelSpan (F := F) d.a S) = 3) :
    let R := labelSpan (F := F) (fun i => polarDualCoordinates (d.a i)) S
    finrank F R = 3 ∧ R ≤ labelKernel d.a S ∧
      ∀ r ∈ R, ∀ w ∈ labelKernel d.a S, zornPolar r w = 0 := by
  dsimp only
  let R := labelSpan (F := F) (fun i => polarDualCoordinates (d.a i)) S
  have hR : finrank F R = 3 := (finrank_labelSpan_unchanged_of_injective d.a S polarDualCoordinatesLinear
    (Function.LeftInverse.injective polarDualCoordinates_involutive)).trans hRank
  have hOrth : ∀ r ∈ R, ∀ w ∈ labelKernel d.a S, zornPolar r w = 0 := by
    intro r hr w hw
    let K := LinearMap.ker ((zornPolarForm (R := F)).flip w)
    have hRK : R ≤ K := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,hi,rfl⟩
      change zornPolar (polarDualCoordinates (d.a i)) w = 0
      rw [← dot_polarDualCoordinates]
      exact (mem_labelKernel _ _ _).mp hw i hi
    exact hRK hr
  have hPZ := zorn_four_label_rank_three_normals_polar_zero d S hS hRank
  refine ⟨hR,fun r hr => ?_,hOrth⟩
  apply (mem_labelKernel _ _ _).mpr
  intro i hi
  rw [dot_polarDualCoordinates,zornPolar_symm]
  exact hPZ r hr _ (Submodule.subset_span ⟨i,hi,rfl⟩)

end Circuit

end OctonionRank
