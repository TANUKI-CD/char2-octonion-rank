import OctonionRank.LowerBound.LocalDiagonalExtension
import OctonionRank.LowerBound.ActualFourCopyExtension
import OctonionRank.LowerBound.ActualSpinBridge

namespace OctonionRank

open Module
open scoped BigOperators

variable {F : Type*} [Field F]

theorem spin_four_terms_resolve_null_graph (t : F)
    (b : Fin 4 → Dual F (Vec 4 F × Vec 4 F)) (c : Fin 4 → Vec 4 F × Vec 4 F)
    (h : ∀ u v : Vec 4 F, (∑ i, b i (u,v) • c i) = (t • (t • u + v),t • u + v)) :
    ∃ e : Vec 4 F ≃ₗ[F] Vec 4 F,
      (∀ i, c i = (t • e (Pi.single i 1),e (Pi.single i 1))) ∧
      ∀ i u v, b i (u,v) = e.symm (t • u + v) i := by
  classical
  let C := (Pi.basisFun F (Fin 4)).constr F c
  let P := (LinearMap.snd F (Vec 4 F) (Vec 4 F)).comp C
  let B := LinearMap.pi b
  have hC (w : Vec 4 F) : C w = ∑ i, w i • c i := by simp [C]
  have hCB (u v : Vec 4 F) : C (B (u,v)) = (t • (t • u + v),t • u + v) := by
    rw [hC]
    exact h u v
  have hP (u v : Vec 4 F) : P (B (u,v)) = t • u + v := congrArg Prod.snd (hCB u v)
  have hSurj : Function.Surjective P := by
    intro v
    refine ⟨B (0,v),?_⟩
    rw [hP,smul_zero,zero_add]
  have hInj : Function.Injective P :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hSurj
  let e := LinearEquiv.ofBijective P ⟨hInj,hSurj⟩
  have hB (u v : Vec 4 F) : B (u,v) = e.symm (t • u + v) := by
    apply e.injective
    rw [e.apply_symm_apply]
    exact hP u v
  have hGraph (v : Vec 4 F) : C v = (t • e v,e v) := by
    have he := hCB 0 (e v)
    rw [hB,smul_zero,zero_add,e.symm_apply_apply] at he
    exact he
  refine ⟨e,fun i => ?_,fun i u v => congrFun (hB u v) i⟩
  have he : C (Pi.single i 1) = c i := by
    rw [hC]
    simp [Pi.single_apply,ite_smul]
  exact he.symm.trans (hGraph _)

theorem spin_group_resolved_factors_on_null_graph {r : ℕ}
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) r)
    (e f : (Vec 4 F × Vec 4 F) ≃ₗ[F] Vec 8 F)
    (x : Vec 8 F) (a : Fin 4 ≃ activeLabels d x) (t : F)
    (h : ∀ u v, f.symm (zorn x (e (u,v))) = (t • (t • u + v),t • u + v)) :
    ∃ V : Vec 4 F ≃ₗ[F] Vec 4 F,
      (∀ i : Fin 4, f.symm (d.c (a i).1) = (t • V (Pi.single i 1),V (Pi.single i 1))) ∧
      ∀ i u v, dot (d.a (a i).1) x * dot (d.b (a i).1) (e (u,v)) =
        V.symm (t • u + v) i := by
  let b (i : Fin 4) : Dual F (Vec 4 F × Vec 4 F) :=
    dot (d.a (a i).1) x • (dotLinear (d.b (a i).1)).comp e.toLinearMap
  let c (i : Fin 4) := f.symm (d.c (a i).1)
  have hSum (u v : Vec 4 F) : (∑ i, b i (u,v) • c i) = (t • (t • u + v),t • u + v) := by
    change spinGroupContribution d e f a x (u,v) = _
    rw [spinGroupContribution_eq_sum,← Finset.sum_coe_sort (activeLabels d x)]
    rw [spin_term_sum_on_active d e f x (u,v) (activeLabels d x) (by rfl)]
    exact h u v
  exact spin_four_terms_resolve_null_graph t b c hSum

theorem spin_dyad_null_graph_coordinates [CharP F 2]
    (b : Dual F (Vec 4 F × Vec 4 F)) (c : Vec 4 F × Vec 4 F) (t α : F) (hα : α ≠ 0)
    (B : Vec 4 F ≃ₗ[F] Vec 4 F) (i : Fin 4)
    (hc : c = (t • B (Pi.single i 1),B (Pi.single i 1)))
    (hb : ∀ u v, α * b (u,v) = B.symm (t • u + v) i) :
    spinXi (spinDyad b c) = 0 ∧
      spinLowerLeft (spinDyad b c) ∈ (spinBasisScalingLinear B).range := by
  have hb0 (u : Vec 4 F) : b (0,u) = α⁻¹ * B.symm u i := by
    apply mul_left_cancel₀ hα
    rw [hb,smul_zero,zero_add,← mul_assoc,mul_inv_cancel₀ hα,one_mul]
  have hb1 (u : Vec 4 F) : b (u,0) = α⁻¹ * (t * B.symm u i) := by
    apply mul_left_cancel₀ hα
    rw [hb,add_zero,map_smul,← mul_assoc,mul_inv_cancel₀ hα,one_mul]
    rfl
  constructor
  · apply LinearMap.ext
    intro u
    rw [spin_dyad_xi_apply,hc,hb0,hb1,Prod.fst,Prod.snd,smul_smul,
      show α⁻¹ * B.symm u i * t = α⁻¹ * (t * B.symm u i) by ring,← two_smul F]
    have hTwo : (2 : F) = 0 := CharP.cast_eq_zero F 2
    rw [hTwo,zero_smul]
    rfl
  · classical
    refine ⟨Pi.single i (α⁻¹ * t),?_⟩
    apply LinearMap.ext
    intro v
    change spinBasisScaling B (Pi.single i (α⁻¹ * t)) v = b (v,0) • c.2
    rw [hc,hb1,Prod.snd,spinBasisScaling_eq_sum]
    rw [Finset.sum_eq_single i]
    · rw [Pi.single_eq_same,mul_assoc]
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj,zero_mul,zero_smul]
    · simp

theorem zorn_canonical_spin_evaluations [CharP F 2]
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (g : ZornAutotopy F) :
    let e := (standardSpinCoordinates (F := F)).trans g.second
    let f := (standardSpinCoordinates (F := F)).trans g.output
    let a := (firstTermEvaluation d).comp g.first.toLinearMap
    let b (i : Fin 18) := (dotLinear (d.b i)).comp e.toLinearMap
    let c (i : Fin 18) := f.symm (d.c i)
    (∀ x w, f.symm (zorn (g.first x) (e w)) = standardSpinSlice x w) ∧
    ∀ x, standardSpinSlice x = ∑ i, a x i • spinDyad (b i) (c i) := by
  dsimp only
  let e := (standardSpinCoordinates (F := F)).trans g.second
  let f := (standardSpinCoordinates (F := F)).trans g.output
  let a := (firstTermEvaluation d).comp g.first.toLinearMap
  let b (i : Fin 18) := (dotLinear (d.b i)).comp e.toLinearMap
  let c (i : Fin 18) := f.symm (d.c i)
  have hCanon (x : Vec 8 F) (w : Vec 4 F × Vec 4 F) :
      f.symm (zorn (g.first x) (e w)) = standardSpinSlice x w := by
    change f.symm (zorn (g.first x) (g.second (standardSpinCoordinates w))) = _
    rw [g.law]
    change standardSpinCoordinates.symm (g.output.symm (g.output _)) = _
    rw [LinearEquiv.symm_apply_apply]
    rfl
  refine ⟨hCanon,fun x => ?_⟩
  apply LinearMap.ext
  intro v
  have h := spin_term_sum_on_active d e f (g.first x) v Finset.univ (Finset.subset_univ _)
  rw [Finset.sum_coe_sort (Finset.univ : Finset (Fin 18))
    (fun i => (dot (d.a i) (g.first x) * dot (d.b i) (e v)) • f.symm (d.c i))] at h
  change (∑ i, (a x i * b i v) • c i) = f.symm (zorn (g.first x) (e v)) at h
  rw [hCanon] at h
  simpa only [LinearMap.sum_apply,LinearMap.smul_apply,spinDyad,LinearMap.smulRight_apply,smul_smul] using h.symm

theorem zorn_three_short_frame_impossible [CharP F 2] [IsAlgClosed F]
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (p q z : Vec 8 F) (hp : zornNorm p = 0) (hq : zornNorm q = 0)
    (hpq : zornPolar p q = 1) (hpz : zornPolar p z = 0) (hqz : zornPolar q z = 0)
    (hz : zornNorm z = 1)
    (E : Finset (Fin 18)) (hE : E.card = 6) (hERank : finrank F (labelSpan (F := F) d.a E) = 5)
    (hEzero : ∀ i ∈ E, dot (d.a i) p = 0 ∧ dot (d.a i) q = 0 ∧ dot (d.a i) z = 0)
    (t : F) (ht : t ≠ 0)
    (hP : (activeLabels d p).card = 4) (hQ : (activeLabels d q).card = 4)
    (hR : (activeLabels d (zornConicParameter p q z (some t))).card = 4) : False := by
  classical
  let X := zornConicParameter p q z (some t)
  let L := Finset.univ \ E
  let P := activeLabels d p
  let Q := activeLabels d q
  let R := activeLabels d X
  let param := zornConicParameter p q z
  have hZero : param (some 0) = q := by simp [param,zornConicParameter]
  obtain ⟨hParam,hPair⟩ := zorn_conic_parameters_properties p q z hp hq hpq hpz hqz hz
  have hDis (i j : Option F) (hij : i ≠ j)
      (hi : (activeLabels d (param i)).card = 4) (hj : (activeLabels d (param j)).card = 4) :
      Disjoint (activeLabels d (param i)) (activeLabels d (param j)) := by
    apply zorn_short_pair_disjoint d (hParam i).1 _ hi hj
    intro s hs
    apply hPair i j hij
    change zornPolar (param i) (param j) = 0
    rw [hs,zornPolar_smul_right,zornPolar_self,(hParam i).2.1,mul_zero,mul_zero]
  have hPQ : Disjoint P Q := by
    have hq' : (activeLabels d (param (some 0))).card = 4 := by rwa [hZero]
    have h := hDis none (some 0) (by simp) hP hq'
    rwa [hZero] at h
  have hPR : Disjoint P R := hDis none (some t) (by simp) hP hR
  have hQR : Disjoint Q R := by
    have hq' : (activeLabels d (param (some 0))).card = 4 := by rwa [hZero]
    have h := hDis (some 0) (some t) (fun he => ht (Option.some.inj he).symm) hq' hR
    rwa [hZero] at h
  have hSub (x : Vec 8 F) (hx : ∀ i ∈ E, dot (d.a i) x = 0) : activeLabels d x ⊆ L :=
    fun i hi => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun he => (mem_activeLabels _ _ _).mp hi (hx i he)⟩
  have hPart : P ∪ Q ∪ R = L := by
    apply Finset.eq_of_subset_of_card_le
    · apply Finset.union_subset (Finset.union_subset (hSub p (fun i hi => (hEzero i hi).1))
        (hSub q (fun i hi => (hEzero i hi).2.1)))
      apply hSub
      intro i hi
      change dot (d.a i) (zornConicParameter p q z (some t)) = 0
      rw [dot_conic_parameter_some,(hEzero i hi).1,(hEzero i hi).2.1,(hEzero i hi).2.2]
      ring
    · rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hPR,hQR⟩),
        Finset.card_union_of_disjoint hPQ,hP,hQ,hR]
      change (Finset.univ \ E).card ≤ _
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ E),Finset.card_univ,Fintype.card_fin,hE]
  obtain ⟨g,hp',hq',hz',_⟩ := zorn_smooth_frame_from_standard_autotopy p q z hp hq hpq hpz hqz hz
  let e := (standardSpinCoordinates (F := F)).trans g.second
  let f := (standardSpinCoordinates (F := F)).trans g.output
  let a := (firstTermEvaluation d).comp g.first.toLinearMap
  let b (i : Fin 18) := (dotLinear (d.b i)).comp e.toLinearMap
  let c (i : Fin 18) := f.symm (d.c i)
  obtain ⟨hCanon,hSlices⟩ := zorn_canonical_spin_evaluations d g
  have hSpin (s w r : F) (u v : Vec 4 F) :
      f.symm (zorn (s • p + w • q + r • z) (e (u,v))) =
        (s • u + r • v,r • u + w • v) := by
    have h := hCanon (s • Pi.single 0 1 + w • Pi.single 7 1 +
      r • ((zornStandardQuadFrame (F := F)).u₂ + zornStandardQuadFrame.v₂)) (u,v)
    rw [map_add,map_add,map_smul,map_smul,map_smul,hp',hq',hz',standard_spin_frame_slice] at h
    exact h
  let kP : Fin 4 ≃ P := (Finset.equivFinOfCardEq hP).symm
  let kQ : Fin 4 ≃ Q := (Finset.equivFinOfCardEq hQ).symm
  let kR : Fin 4 ≃ R := (Finset.equivFinOfCardEq hR).symm
  obtain ⟨U,hUc,hUb⟩ := spin_group_resolved_factors d e f p kP (fun u v => by simpa using hSpin 1 0 0 u v)
  obtain ⟨V,hVc,hVb⟩ := spin_group_resolved_factors_bottom d e f q kQ (fun u v => by simpa using hSpin 0 1 0 u v)
  obtain ⟨B,hBc,hBb⟩ := spin_group_resolved_factors_on_null_graph d e f X kR t (fun u v => by
    have he := hSpin (t^2) 1 t u v
    simpa [X,zornConicParameter,smul_add,smul_smul,pow_two] using he)
  have hCut : finrank F ((termProjection (F := F) E).comp a).range = 5 := by
    change finrank F (((termProjection (F := F) E).comp (firstTermEvaluation d)).comp
      g.first.toLinearMap).range = 5
    rw [LinearMap.range_comp_of_range_eq_top _ g.first.range]
    have h := ((termProjection (F := F) E).comp (firstTermEvaluation d)).finrank_range_add_finrank_ker
    rw [first_evaluation_cut_kernel,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at h
    have hK := labelKernel_finrank d.a E
    omega
  apply locally_diagonal_lower_left_obstructs_full_spin_decomposition a E hE hCut b c hSlices B
  intro i hi
  have hiL : i ∈ L := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hi⟩
  rw [← hPart,Finset.mem_union,Finset.mem_union] at hiL
  rcases hiL with (hiP | hiQ) | hiR
  · let j := kP.symm ⟨i,hiP⟩
    have hji : (kP j).1 = i := congrArg Subtype.val (kP.apply_symm_apply ⟨i,hiP⟩)
    have hOut : c i = (U (Pi.single j 1),0) := by
      have h := hUc j
      rwa [hji] at h
    have hIn (v : Vec 4 F) : b i (0,v) = 0 := by
      have h := hUb j 0 v
      rw [hji,map_zero,Pi.zero_apply] at h
      exact (mul_eq_zero.mp h).resolve_left ((mem_activeLabels d p i).mp hiP)
    constructor
    · apply LinearMap.ext
      intro v
      rw [spin_dyad_xi_apply,hOut,hIn,Prod.fst,Prod.snd,zero_smul,smul_zero,add_zero]
      rfl
    · have hLL : spinLowerLeft (spinDyad (b i) (c i)) = 0 := by
        apply LinearMap.ext
        intro v
        change b i (v,0) • (c i).2 = 0
        rw [hOut,Prod.snd,smul_zero]
      rw [hLL]
      exact Submodule.zero_mem _
  · let j := kQ.symm ⟨i,hiQ⟩
    have hji : (kQ j).1 = i := congrArg Subtype.val (kQ.apply_symm_apply ⟨i,hiQ⟩)
    have hOut : c i = (0,V (Pi.single j 1)) := by
      have h := hVc j
      rwa [hji] at h
    have hIn (v : Vec 4 F) : b i (v,0) = 0 := by
      have h := hVb j v 0
      rw [hji,map_zero,Pi.zero_apply] at h
      exact (mul_eq_zero.mp h).resolve_left ((mem_activeLabels d q i).mp hiQ)
    constructor
    · apply LinearMap.ext
      intro v
      rw [spin_dyad_xi_apply,hOut,hIn,Prod.fst,Prod.snd,smul_zero,zero_smul,add_zero]
      rfl
    · have hLL : spinLowerLeft (spinDyad (b i) (c i)) = 0 := by
        apply LinearMap.ext
        intro v
        change b i (v,0) • (c i).2 = 0
        rw [hIn,zero_smul]
      rw [hLL]
      exact Submodule.zero_mem _
  · let j := kR.symm ⟨i,hiR⟩
    have hji : (kR j).1 = i := congrArg Subtype.val (kR.apply_symm_apply ⟨i,hiR⟩)
    apply spin_dyad_null_graph_coordinates (b i) (c i) t (dot (d.a i) X)
      ((mem_activeLabels d X i).mp hiR) B j
    · have h := hBc j
      rwa [hji] at h
    · intro u v
      have h := hBb j u v
      rwa [hji] at h

theorem smooth_spin_frame_linearIndependent [CharP F 2]
    (p q z : Vec 8 F) (hpq : zornPolar p q = 1) (hpz : zornPolar p z = 0)
    (hqz : zornPolar q z = 0) (hz : zornNorm z = 1) :
    LinearIndependent F ![p,q,z] := by
  apply Fintype.linearIndependent_iff.mpr
  intro v hv i
  rw [Fin.sum_univ_three] at hv
  change v 0 • p + v 1 • q + v 2 • z = 0 at hv
  have h0 : v 0 = 0 := by
    have h := congrArg (zornPolar q) hv
    rw [zornPolar_add_right,zornPolar_add_right,zornPolar_smul_right,zornPolar_smul_right,
      zornPolar_smul_right,zornPolar_symm q p,hpq,zornPolar_alternating,hqz] at h
    simpa [zornPolar] using h
  have h1 : v 1 = 0 := by
    have h := congrArg (zornPolar p) hv
    rw [zornPolar_add_right,zornPolar_add_right,zornPolar_smul_right,zornPolar_smul_right,
      zornPolar_smul_right,zornPolar_alternating,hpq,hpz] at h
    simpa [zornPolar] using h
  have hz0 : z ≠ 0 := by
    intro h
    simp [h,zornNorm] at hz
  have h2 : v 2 = 0 := by
    rw [h0,h1,zero_smul,zero_smul,zero_add,zero_add] at hv
    exact (smul_eq_zero.mp hv).resolve_right hz0
  fin_cases i <;> assumption

theorem zorn_three_short_conic_frame_impossible [CharP F 2] [IsAlgClosed F]
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (p q z : Vec 8 F) (hp : zornNorm p = 0) (hq : zornNorm q = 0)
    (hpq : zornPolar p q = 1) (hpz : zornPolar p z = 0) (hqz : zornPolar q z = 0) (hz : zornNorm z = 1)
    (t : F) (ht : t ≠ 0) (hP : (activeLabels d p).card = 4) (hQ : (activeLabels d q).card = 4)
    (hR : (activeLabels d (zornConicParameter p q z (some t))).card = 4) : False := by
  classical
  let param := zornConicParameter p q z
  let X := param (some t)
  let P := activeLabels d p
  let Q := activeLabels d q
  let R := activeLabels d X
  let E := Finset.univ \ (P ∪ Q ∪ R)
  obtain ⟨hParam,hPair⟩ := zorn_conic_parameters_properties p q z hp hq hpq hpz hqz hz
  have hZero : param (some 0) = q := by simp [param,zornConicParameter]
  have hQ' : (activeLabels d (param (some 0))).card = 4 := by rwa [hZero]
  have hDis (i j : Option F) (hij : i ≠ j)
      (hi : (activeLabels d (param i)).card = 4) (hj : (activeLabels d (param j)).card = 4) :
      Disjoint (activeLabels d (param i)) (activeLabels d (param j)) := by
    apply zorn_short_pair_disjoint d (hParam i).1 _ hi hj
    intro s h
    apply hPair i j hij
    change zornPolar (param i) (param j) = 0
    rw [h,zornPolar_smul_right,zornPolar_self,(hParam i).2.1,mul_zero,mul_zero]
  have hPQ : Disjoint P Q := by
    have h := hDis none (some 0) (by simp) hP hQ'
    rwa [hZero] at h
  have hPR : Disjoint P R := hDis none (some t) (by simp) hP hR
  have hQR : Disjoint Q R := by
    have h := hDis (some 0) (some t) (fun he => ht (Option.some.inj he).symm) hQ' hR
    rwa [hZero] at h
  have hE : E.card = 6 := by
    change (Finset.univ \ (P ∪ Q ∪ R)).card = 6
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hPR,hQR⟩),
      Finset.card_union_of_disjoint hPQ,hP,hQ,hR]
  have hEzero (i : Fin 18) (hi : i ∈ E) :
      dot (d.a i) p = 0 ∧ dot (d.a i) q = 0 ∧ dot (d.a i) z = 0 := by
    have h := (Finset.mem_sdiff.mp hi).2
    simp only [Finset.mem_union,not_or] at h
    have hip := not_ne_iff.mp (fun hn => h.1.1 ((mem_activeLabels _ _ _).mpr hn))
    have hiq := not_ne_iff.mp (fun hn => h.1.2 ((mem_activeLabels _ _ _).mpr hn))
    have hir : dot (d.a i) (zornConicParameter p q z (some t)) = 0 :=
      not_ne_iff.mp (fun hn => h.2 ((mem_activeLabels _ _ _).mpr hn))
    rw [dot_conic_parameter_some,hip,hiq,zero_mul,zero_add,zero_add] at hir
    exact ⟨hip,hiq,(mul_eq_zero.mp hir).resolve_right ht⟩
  let W := labelKernel d.a E
  have hpW : p ∈ W := (mem_labelKernel _ _ _).mpr (fun i hi => (hEzero i hi).1)
  have hqW : q ∈ W := (mem_labelKernel _ _ _).mpr (fun i hi => (hEzero i hi).2.1)
  have hzW : z ∈ W := (mem_labelKernel _ _ _).mpr (fun i hi => (hEzero i hi).2.2)
  have hN : zornNorm (p+q) ≠ 0 := by rw [zornNorm_add,hp,hq,hpq,zero_add,zero_add]; exact one_ne_zero
  have hW : 3 ≤ finrank F W := by
    let v : Fin 3 → Vec 8 F := ![p,q,z]
    have hSub : Submodule.span F (Set.range v) ≤ W := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      fin_cases i <;> assumption
    have h := Submodule.finrank_mono hSub
    rw [finrank_span_eq_card (smooth_spin_frame_linearIndependent p q z hpq hpz hqz hz),Fintype.card_fin] at h
    exact h
  have hLower := zorn_nonnul_subspace_support_lower d W hW (p+q) (W.add_mem hpW hqW) hN
  have hUpper : (subspaceSupport d.a W).card ≤ 12 := by
    refine (Finset.card_le_card (subspaceSupport_labelKernel_subset d.a E)).trans_eq ?_
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ E),Finset.card_univ,Fintype.card_fin,hE]
  have hRank := labelKernel_finrank d.a E
  change finrank F W + _ = _ at hRank
  have hERank : finrank F (labelSpan (F := F) d.a E) = 5 := by omega
  exact zorn_three_short_frame_impossible d p q z hp hq hpq hpz hqz hz E hE hERank hEzero
    t ht hP hQ hR

theorem zorn_three_pairwise_nonorthogonal_shorts_impossible [CharP F 2] [IsAlgClosed F]
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (p q₀ r : Vec 8 F) (hp : zornNorm p = 0) (hq₀ : zornNorm q₀ = 0)
    (hr : zornNorm r = 0) (hpq₀ : zornPolar p q₀ ≠ 0)
    (hpr : zornPolar p r ≠ 0) (hq₀r : zornPolar q₀ r ≠ 0)
    (hP : (activeLabels d p).card = 4) (hQ₀ : (activeLabels d q₀).card = 4)
    (hR : (activeLabels d r).card = 4) : False := by
  let q := (zornPolar p q₀)⁻¹ • q₀
  have hq : zornNorm q = 0 := by
    change zornNorm ((zornPolar p q₀)⁻¹ • q₀) = _
    rw [zornNorm_smul,hq₀,mul_zero]
  have hpq : zornPolar p q = 1 := by
    change zornPolar p ((zornPolar p q₀)⁻¹ • q₀) = _
    rw [zornPolar_smul_right,inv_mul_cancel₀ hpq₀]
  have hQ : (activeLabels d q).card = 4 := by
    change (activeLabels d ((zornPolar p q₀)⁻¹ • q₀)).card = _
    rw [activeLabels_scale_nonzero d _ (inv_ne_zero hpq₀),hQ₀]
  let a := zornPolar q r
  let b := zornPolar p r
  have ha : a ≠ 0 := by
    change zornPolar ((zornPolar p q₀)⁻¹ • q₀) r ≠ 0
    rw [zornPolar_smul_left]
    exact mul_ne_zero (inv_ne_zero hpq₀) hq₀r
  let w := r - (a • p + b • q)
  have hwp : zornPolar p w = 0 := by
    change zornPolar p (r - (a • p + b • q)) = 0
    rw [zornPolar_sub_right,zornPolar_add_right,zornPolar_smul_right,zornPolar_smul_right,
      zornPolar_alternating,hpq,mul_zero,mul_one,zero_add,sub_self]
  have hwq : zornPolar q w = 0 := by
    change zornPolar q (r - (a • p + b • q)) = 0
    rw [zornPolar_sub_right,zornPolar_add_right,zornPolar_smul_right,zornPolar_smul_right,
      zornPolar_symm q p,hpq,zornPolar_alternating,mul_zero,mul_one,add_zero,sub_self]
  have hSplit : a • p + b • q + w = r := by
    change a • p + b • q + (r - (a • p + b • q)) = _
    abel
  have hNormW : zornNorm w = a*b := by
    have h := congrArg zornNorm hSplit
    rw [hr,zornNorm_add,zornNorm_add,zornNorm_smul,zornNorm_smul,hp,hq,mul_zero,mul_zero,
      zero_add,zornPolar_smul_left,zornPolar_smul_right,hpq,mul_one,zero_add,
      zornPolar_add_left,zornPolar_smul_left,zornPolar_smul_left,hwp,hwq,mul_zero,mul_zero,
      add_zero,add_zero] at h
    have hTwo : (2 : F) = 0 := CharP.cast_eq_zero F 2
    linear_combination h - (a*b)*hTwo
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (a*b) zero_lt_two
  have hc0 : c ≠ 0 := fun h => (mul_ne_zero ha hpr) (by simpa [h] using hc.symm)
  let z := c⁻¹ • w
  have hpz : zornPolar p z = 0 := by rw [zornPolar_smul_right,hwp,mul_zero]
  have hqz : zornPolar q z = 0 := by rw [zornPolar_smul_right,hwq,mul_zero]
  have hz : zornNorm z = 1 := by
    change zornNorm (c⁻¹ • w) = _
    rw [zornNorm_smul,inv_pow,hNormW,← hc,inv_mul_cancel₀ (pow_ne_zero _ hc0)]
  let t := c / b
  have ht : t ≠ 0 := div_ne_zero hc0 hpr
  have hbt : b * t = c := mul_div_cancel₀ _ hpr
  have hbt2 : b * t^2 = a := by
    apply mul_right_cancel₀ hpr
    calc
      b * t^2 * b = (b*t)^2 := by ring
      _ = a*b := by rw [hbt,hc]
  have hRframe : b • zornConicParameter p q z (some t) = r := by
    change b • (t^2 • p + q + t • z) = r
    rw [smul_add,smul_add,smul_smul b (t^2) p,smul_smul b t z,hbt,hbt2]
    change a • p + b • q + c • (c⁻¹ • w) = r
    rw [smul_smul c c⁻¹ w,mul_inv_cancel₀ hc0,one_smul,hSplit]
  have hR' : (activeLabels d (zornConicParameter p q z (some t))).card = 4 := by
    rw [← hRframe,activeLabels_scale_nonzero d b hpr] at hR
    exact hR
  exact zorn_three_short_conic_frame_impossible d p q z hp hq hpq hpz hqz hz t ht hP hQ hR'

end OctonionRank
