import OctonionRank.LowerBound.FourCopyExtension
import OctonionRank.LowerBound.TriadSpinSplit
import OctonionRank.LowerBound.SliceJoin
import OctonionRank.LowerBound.OneShortTriads

namespace OctonionRank

open Module
open scoped BigOperators

variable {F : Type*} [Field F] [CharP F 2]

theorem standard_spin_frame_slice (s t r : F) (u v : Vec 4 F) :
    standardSpinSlice (s • Pi.single 0 1 + t • Pi.single 7 1 +
      r • ((zornStandardQuadFrame (F := F)).u₂ + zornStandardQuadFrame.v₂)) (u,v) =
      (s • u + r • v,r • u + t • v) := by
  let x : Vec 8 F := s • Pi.single 0 1 + t • Pi.single 7 1 +
    r • ((zornStandardQuadFrame (F := F)).u₂ + zornStandardQuadFrame.v₂)
  have hTwo : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have hNeg : (-1 : F) = 1 :=
    (eq_neg_of_add_eq_zero_left (show (1 : F) + 1 = 0 by rw [one_add_one_eq_two,hTwo])).symm
  have h0 : x 0 = s := by simp [x,zornStandardQuadFrame]
  have h7 : x 7 = t := by simp [x,zornStandardQuadFrame]
  have h1 : x 1 = r := by simp [x,zornStandardQuadFrame]
  have h4 : x 4 = r := by simp [x,zornStandardQuadFrame,hNeg]
  have hA (w : Vec 4 F) : standardSpinCopyOperator x w = r • w := by
    funext i
    fin_cases i <;> simp [standardSpinCopyOperator,x,zornStandardQuadFrame,hNeg]
  change standardSpinSlice x (u,v) = _
  rw [standard_spin_slice_blocks,hA,hA,h0,h7,h1,h4,← two_mul,hTwo,zero_mul,zero_smul,add_zero]

theorem zorn_conic_triads_impossible [IsAlgClosed F]
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (p q z : Vec 8 F) (hp : zornNorm p = 0) (hq : zornNorm q = 0)
    (hpq : zornPolar p q = 1) (hpz : zornPolar p z = 0) (hqz : zornPolar q z = 0)
    (hz : zornNorm z = 1)
    (E : Finset (Fin 18)) (hE : E.card = 6) (hERank : finrank F (labelSpan (F := F) d.a E) = 5)
    (hEzero : ∀ i ∈ E, dot (d.a i) p = 0 ∧ dot (d.a i) q = 0 ∧ dot (d.a i) z = 0)
    (D : Fin 4 → Finset ↥(Finset.univ \ E))
    (hDis : ∀ i j, i ≠ j → Disjoint (D i) (D j))
    (hCover : Finset.univ.biUnion D = Finset.univ)
    (hCard : ∀ i, (D i).card = 3)
    (hRank : ∀ i,
      finrank F (labelSpan (F := F) (conicInputGaleRow d (Finset.univ \ E)) (D i)) = 1 ∧
      finrank F (labelSpan (F := F) (conicOutputGaleRow d (Finset.univ \ E)) (D i)) = 1) :
    False := by
  classical
  obtain ⟨g,hp',hq',hz',_⟩ := zorn_smooth_frame_from_standard_autotopy p q z hp hq hpq hpz hqz hz
  let e := (standardSpinCoordinates (F := F)).trans g.second
  let f := (standardSpinCoordinates (F := F)).trans g.output
  have hCanon (x : Vec 8 F) (w : Vec 4 F × Vec 4 F) :
      f.symm (zorn (g.first x) (e w)) = standardSpinSlice x w := by
    change f.symm (zorn (g.first x) (g.second (standardSpinCoordinates w))) = _
    rw [g.law]
    change standardSpinCoordinates.symm (g.output.symm (g.output _)) = _
    rw [LinearEquiv.symm_apply_apply]
    rfl
  have hSpin (s t r : F) (u v : Vec 4 F) :
      zorn (s • p + t • q + r • z) (e (u,v)) = f (s • u + r • v,r • u + t • v) := by
    apply f.symm.injective
    have h := hCanon (s • Pi.single 0 1 + t • Pi.single 7 1 +
      r • ((zornStandardQuadFrame (F := F)).u₂ + zornStandardQuadFrame.v₂)) (u,v)
    rw [map_add,map_add,map_smul,map_smul,map_smul,hp',hq',hz',standard_spin_frame_slice] at h
    rwa [f.symm_apply_apply]
  have hz0 : zornNorm z ≠ 0 := by simp [hz]
  obtain ⟨u,hInd,_,_,hVan,hSym⟩ :=
    conic_triad_spin_split d p q z E hE hz0 hEzero e f hSpin D hDis hCover hCard hRank
  let β := basisOfLinearIndependentOfCardEqFinrank hInd (Module.finrank_fintype_fun_eq_card F).symm
  let w := β.equivFun.symm
  have hAxis (i : Fin 4) : spinCopyAxis w i = u i := by
    change β.equivFun.symm (Pi.single i 1) = _
    rw [Basis.equivFun_symm_single,coe_basisOfLinearIndependentOfCardEqFinrank]
  let a := (firstTermEvaluation d).comp g.first.toLinearMap
  let b (i : Fin 18) := (dotLinear (d.b i)).comp e.toLinearMap
  let c (i : Fin 18) := f.symm (d.c i)
  have hCut : finrank F ((termProjection (F := F) E).comp a).range = 5 := by
    change finrank F (((termProjection (F := F) E).comp (firstTermEvaluation d)).comp
      g.first.toLinearMap).range = 5
    rw [LinearMap.range_comp_of_range_eq_top _ g.first.range]
    have h := ((termProjection (F := F) E).comp (firstTermEvaluation d)).finrank_range_add_finrank_ker
    rw [first_evaluation_cut_kernel,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at h
    have hK := labelKernel_finrank d.a E
    omega
  have hSlices (x : Vec 8 F) : standardSpinSlice x = ∑ i, a x i • spinDyad (b i) (c i) := by
    apply LinearMap.ext
    intro v
    have h := spin_term_sum_on_active d e f (g.first x) v Finset.univ (Finset.subset_univ _)
    rw [Finset.sum_coe_sort (Finset.univ : Finset (Fin 18))
      (fun i => (dot (d.a i) (g.first x) * dot (d.b i) (e v)) • f.symm (d.c i))] at h
    change (∑ i, (a x i * b i v) • c i) = f.symm (zorn (g.first x) (e v)) at h
    rw [hCanon] at h
    simpa only [LinearMap.sum_apply,LinearMap.smul_apply,spinDyad,LinearMap.smulRight_apply,smul_smul] using h.symm
  apply four_copy_local_obstructs_full_spin_decomposition a E hE hCut b c hSlices w
  intro k hk
  let L := Finset.univ \ E
  let j : L ↪ Fin 18 := Function.Embedding.subtype _
  let S (i : Fin 4) := (D i).map j
  have hkL : k ∈ L := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hk⟩
  have hkD : (⟨k,hkL⟩ : L) ∈ Finset.univ.biUnion D := hCover.symm ▸ Finset.mem_univ _
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hkD
  have hki : k ∈ S i := Finset.mem_map.mpr ⟨⟨k,hkL⟩,hi,rfl⟩
  obtain ⟨s,t,r,hTop,hBot⟩ := hSym i k hki
  let G := spinDyad (b k) (c k)
  change G (u i,0) = _ at hTop
  change G (0,u i) = _ at hBot
  have hPair (j : Fin 4) : j = i ∨ (G (u j,0) = 0 ∧ G (0,u j) = 0) := by
    by_cases h : j = i
    · exact Or.inl h
    · refine Or.inr ⟨?_,?_⟩
      · have he := hVan i j (Ne.symm h) k hki (u j,0) ⟨Submodule.subset_span (by simp),Submodule.zero_mem _⟩
        change dot (d.b k) (e (u j,0)) • c k = 0
        rw [he,zero_smul]
      · have he := hVan i j (Ne.symm h) k hki (0,u j) ⟨Submodule.zero_mem _,Submodule.subset_span (by simp)⟩
        change dot (d.b k) (e (0,u j)) • c k = 0
        rw [he,zero_smul]
  refine ⟨?_,?_⟩
  · change spinXi G = 0
    apply β.ext
    intro j
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
    change (G (0,u j)).1 + (G (u j,0)).2 = 0
    rcases hPair j with rfl | ⟨h1,h2⟩
    · rw [hTop,hBot]
      change r • u j + r • u j = 0
      rw [← two_smul F, (show (2 : F) = 0 from CharP.cast_eq_zero F 2),zero_smul]
    · rw [h1,h2]
      exact zero_add 0
  · change ∀ j, G (spinCopyAxis w j,0) ∈ spinCopyPlane w j ∧
      G (0,spinCopyAxis w j) ∈ spinCopyPlane w j
    intro j
    unfold spinCopyPlane
    rw [hAxis]
    rcases hPair j with rfl | ⟨h1,h2⟩
    · rw [hTop,hBot]
      exact ⟨⟨Submodule.smul_mem _ _ (Submodule.subset_span (by simp)),
        Submodule.smul_mem _ _ (Submodule.subset_span (by simp))⟩,
        ⟨Submodule.smul_mem _ _ (Submodule.subset_span (by simp)),
          Submodule.smul_mem _ _ (Submodule.subset_span (by simp))⟩⟩
    · rw [h1,h2]
      exact ⟨Submodule.zero_mem _,Submodule.zero_mem _⟩

theorem zorn_small_conic_roots_impossible [IsAlgClosed F]
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (p q z : Vec 8 F) (hp : zornNorm p = 0) (hq : zornNorm q = 0)
    (hpq : zornPolar p q = 1) (hpz : zornPolar p z = 0) (hqz : zornPolar q z = 0)
    (hz : zornNorm z = 1)
    (E : Finset (Fin 18)) (hE : E.card = 6) (hERank : finrank F (labelSpan (F := F) d.a E) = 5)
    (hEzero : ∀ i ∈ E, dot (d.a i) p = 0 ∧ dot (d.a i) q = 0 ∧ dot (d.a i) z = 0)
    (hSmall : ∀ t : Option F, (conicZeroLabels d E p q z t).card ≤ 3) : False := by
  obtain ⟨D,hDis,hCover,hData⟩ :=
    zorn_small_conic_roots_give_four_triads d p q z hp hq hpq hpz hqz hz E hE hEzero hSmall
  exact zorn_conic_triads_impossible d p q z hp hq hpq hpz hqz hz E hE hERank hEzero D hDis hCover
    (fun i => (hData i).1) (fun i => (hData i).2)

theorem zorn_one_short_without_quartic_impossible [IsAlgClosed F]
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (p q z : Vec 8 F) (hp : zornNorm p = 0) (hq : zornNorm q = 0)
    (hpq : zornPolar p q = 1) (hpz : zornPolar p z = 0) (hqz : zornPolar q z = 0)
    (hz : zornNorm z = 1)
    (E : Finset (Fin 18)) (hE : E.card = 6) (hERank : finrank F (labelSpan (F := F) d.a E) = 5)
    (hEzero : ∀ i ∈ E, dot (d.a i) p = 0 ∧ dot (d.a i) q = 0 ∧ dot (d.a i) z = 0)
    (hP : (activeLabels d p).card = 4)
    (hNoA : ∀ x : Vec 8 F, x ≠ 0 → zornNorm x = 0 →
      (activeLabels d x).card ≠ 5 ∧ (activeLabels d x).card ≠ 6 ∧ (activeLabels d x).card ≠ 7)
    (hNoShort : ∀ t : F, (activeLabels d (zornConicParameter p q z (some t))).card ≠ 4)
    (hNoQuartic : ∀ t : F, (conicZeroLabels d E p q z (some t)).card ≠ 4) : False := by
  obtain ⟨D,hDis,hCover,hData⟩ :=
    zorn_one_short_without_quartic_gives_four_triads d p q z hp hq hpq hpz hqz hz E hE hEzero
      hP hNoA hNoShort hNoQuartic
  exact zorn_conic_triads_impossible d p q z hp hq hpq hpz hqz hz E hE hERank hEzero D hDis hCover
    (fun i => (hData i).1) (fun i => (hData i).2)

end OctonionRank
