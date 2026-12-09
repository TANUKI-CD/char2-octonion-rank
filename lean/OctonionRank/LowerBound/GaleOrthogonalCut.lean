import OctonionRank.LowerBound.GaleResidues
import OctonionRank.LowerBound.ReducibleOpposingKernels

namespace OctonionRank

open Module
open scoped BigOperators

variable {F ι X W : Type*} [Field F] [Fintype ι] [DecidableEq ι]
variable [AddCommGroup X] [Module F X] [AddCommGroup W] [Module F W]

theorem gale_coordinate_image_of_opposing_orthogonality
    (B : X →ₗ[F] (ι → F)) (C : (ι → F) →ₗ[F] W)
    (A : Finset ι) (D : (A → F) ≃ₗ[F] (A → F))
    (hImage : ∀ u ∈ B.range.comap (termEmbedding (F := F) A),
      C (termEmbedding A (D u)) ∈ (C.domRestrict (termProjection (F := F) A).ker).range)
    (hDim : finrank F (B.range.comap (termEmbedding (F := F) A)) + finrank F C.range =
      finrank F (C.domRestrict (termProjection (F := F) A).ker).range + Fintype.card A) :
    (B.range.comap (termEmbedding (F := F) A)).map D.toLinearMap =
      C.ker.map (termProjection (F := F) A) := by
  let J := termEmbedding (F := F) A
  let P := termProjection (F := F) A
  let I := B.range.comap J
  have hPJ (v : A → F) : P (J v) = v := by
    funext i
    change J v i.1 = _
    rw [termEmbedding_apply,dite_eq_left i.2]
  have hEq := rank_after_coordinate_cut C P (fun u => ⟨J u,hPJ u⟩)
  change finrank F (C.domRestrict P.ker).range + finrank F (A → F) =
    finrank F C.range + finrank F (P.domRestrict C.ker).range at hEq
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_coe] at hEq
  have hRange : (P.domRestrict C.ker).range = C.ker.map P := LinearMap.range_domRestrict _ _
  rw [hRange] at hEq
  have hIn : I.map D.toLinearMap ≤ C.ker.map P := by
    rintro _ ⟨u,hu,rfl⟩
    obtain ⟨v,hv⟩ := hImage u hu
    refine ⟨J (D u) - v.1,?_,?_⟩
    · change C (J (D u) - v.1) = 0
      rw [map_sub,show C v.1 = C (J (D u)) from hv,sub_self]
    · rw [map_sub,hPJ,show P v.1 = 0 from v.2,sub_zero]
      rfl
  apply Submodule.eq_of_le_of_finrank_le hIn
  rw [D.finrank_map_eq]
  change finrank F (C.ker.map P) ≤ finrank F I
  rw [Fintype.card_coe] at hDim
  change finrank F I + finrank F C.range = finrank F (C.domRestrict P.ker).range + A.card at hDim
  omega

omit [Fintype ι] in
theorem gale_coordinate_weighted_pairing_zero_of_image
    (B : X →ₗ[F] (ι → F)) (C : (ι → F) →ₗ[F] W)
    (A : Finset ι) (a : A → F) (ha : ∀ i, a i ≠ 0)
    (hImage : (B.range.comap (termEmbedding (F := F) A)).map (termDiagonal a) =
      C.ker.map (termProjection (F := F) A))
    (g : B.range.dualAnnihilator) (f : C.ker) :
    ∑ i : A, (a i)⁻¹ * f.1 i.1 * g.1 (Pi.single i.1 1) = 0 := by
  let J := termEmbedding (F := F) A
  let P := termProjection (F := F) A
  have hmem : P f.1 ∈ (B.range.comap J).map (termDiagonal a) := by
    rw [hImage]
    exact ⟨f.1,f.2,rfl⟩
  obtain ⟨u,hu,he⟩ := hmem
  have hg : g.1 (J u) = 0 := by
    have h := g.2
    rw [Submodule.mem_dualAnnihilator] at h
    exact h _ hu
  have he' (i : A) : u i = (a i)⁻¹ * f.1 i.1 := by
    have h : a i * u i = f.1 i.1 := congrFun he i
    rw [← h,← mul_assoc,inv_mul_cancel₀ (ha i),one_mul]
  have hSum : g.1 (J u) = ∑ i : A, u i * g.1 (Pi.single i.1 1) := by
    have h := linearMap_as_sum_columns (g.1.comp J) u
    change g.1 (J u) = _ at h
    rw [h]
    apply Finset.sum_congr rfl
    intro i _
    change u i * g.1 (J (Pi.single i 1)) = _
    rw [show J (Pi.single i 1) = Pi.single i.1 1 from termEmbedding_single A i]
  rw [hSum] at hg
  simpa only [he'] using hg

theorem zorn_reducible_group_gale_residue_zero [Infinite F]
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (p z q w : Vec 8 F) (hp : p ≠ 0) (hSep : ∀ s : F, z ≠ s • p)
    (hp0 : zornNorm p = 0) (hz0 : zornNorm z = 0) (hpz : zornPolar p z = 0)
    (hw : zornNorm w ≠ 0)
    (L : Finset (Fin 18)) (A : Finset L) (hL : L.card = 12)
    (hW : activeLabels d w ⊆ L) (hQ : activeLabels d q ⊆ L)
    (hWeights : ∀ i : A, dot (d.a i.1.1) q ≠ 0)
    (hSupp : subspaceSupport d.a (zornTangentColumns p z).mulVecLin.range =
      L \ A.map (Function.Embedding.subtype fun i => i ∈ L)) :
    ∀ g : (conicTermInput d L).range.dualAnnihilator,
    ∀ f : (conicTermOutput d L).ker,
      (∑ i : A, (dot (d.a i.1.1) q)⁻¹ * conicOutputGaleRow d L i.1 f *
        conicInputGaleRow d L i.1 g) = 0 := by
  classical
  let B := conicTermInput d L
  let C := conicTermOutput d L
  let j : L ↪ Fin 18 := Function.Embedding.subtype _
  let S := A.map j
  let K := L \ S
  let P := termProjection (F := F) A
  let J := termEmbedding (F := F) A
  let Δ := termDiagonalEquiv (fun i : A => dot (d.a i.1.1) q) hWeights
  let Y := labelKernel d.b K
  let lines := B.range.comap J
  have hWL (i : Fin 18) (hi : i ∉ L) : dot (d.a i) w = 0 := by
    by_contra h
    exact hi (hW ((mem_activeLabels _ _ _).mpr h))
  have hQL (i : Fin 18) (hi : i ∉ L) : dot (d.a i) q = 0 := by
    by_contra h
    exact hi (hQ ((mem_activeLabels _ _ _).mpr h))
  have hWfact := conic_local_factorization d L w hWL
  have hQfact := conic_local_factorization d L q hQL
  have hB : Function.Injective B := by
    intro u v h
    apply (zornLeftEquiv w hw).injective
    exact (LinearMap.congr_fun hWfact u).symm.trans
      ((congrArg (fun y => C (termDiagonal (fun i : L => dot (d.a i.1) w) y)) h).trans
        (LinearMap.congr_fun hWfact v))
  have hC : C.range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro c
    obtain ⟨v,hv⟩ := (zornLeftEquiv w hw).surjective c
    exact ⟨termDiagonal (fun i : L => dot (d.a i.1) w) (B v),
      (LinearMap.congr_fun hWfact v).trans hv⟩
  have hWeights' (i : Fin 18) (hi : i ∈ S) : dot (d.a i) q ≠ 0 := by
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hi
    exact hWeights ⟨u,hu⟩
  have hSubset : S ⊆ L := by
    intro i hi
    obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp hi
    exact u.2
  have hRank := zorn_null_pencil_erasure_rank_loss_sum d p z q w hp hSep hp0 hz0 hpz hw L S hL
    hSubset hW hQ hWeights' hSupp
  have hJ (y : Vec 8 F) (hy : y ∈ Y) : J (P (B y)) = B y := by
    funext i
    rw [termEmbedding_apply]
    by_cases hi : i ∈ A
    · rw [dite_eq_left hi]
      rfl
    · rw [dite_eq_right hi]
      change 0 = dot (d.b i.1) y
      have hk : i.1 ∈ K := by
        refine Finset.mem_sdiff.mpr ⟨i.2,fun him => ?_⟩
        obtain ⟨u,hu,he⟩ := Finset.mem_map.mp him
        exact hi ((j.injective he) ▸ hu)
      exact ((mem_labelKernel _ _ _).mp hy _ hk).symm
  have hY (u : A → F) (y : Vec 8 F) (hu : B y = J u) : y ∈ Y := by
    apply (mem_labelKernel _ _ _).mpr
    intro i hi
    obtain ⟨hiL,hiS⟩ := Finset.mem_sdiff.mp hi
    let m : L := ⟨i,hiL⟩
    have hm : m ∉ A := fun him => hiS (Finset.mem_map.mpr ⟨m,him,rfl⟩)
    have h := congrFun hu m
    change dot (d.b i) y = J u m at h
    rwa [termEmbedding_apply,dite_eq_right hm] at h
  have hLineDim : finrank F lines = finrank F Y := by
    let D := (P.comp B).domRestrict Y
    have hRange : D.range = lines := by
      ext u
      constructor
      · rintro ⟨y,rfl⟩
        change J (P (B y)) ∈ B.range
        rw [hJ _ y.2]
        exact ⟨_,rfl⟩
      · rintro ⟨y,hy⟩
        refine ⟨⟨y,hY u y hy⟩,?_⟩
        change P (B y) = u
        rw [hy]
        funext i
        change J u i.1 = u i
        rw [termEmbedding_apply,dite_eq_left i.2]
    rw [← hRange]
    apply LinearMap.finrank_range_of_inj
    intro u v h
    apply Subtype.ext
    apply hB
    have he := congrArg J h
    change J (P (B u)) = J (P (B v)) at he
    rwa [hJ _ u.2,hJ _ v.2] at he
  have hK : (Finset.univ \ A).map j = K := by
    ext i
    constructor
    · intro h
      obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp h
      refine Finset.mem_sdiff.mpr ⟨u.2,fun he => ?_⟩
      obtain ⟨v,hv,he'⟩ := Finset.mem_map.mp he
      exact (Finset.mem_sdiff.mp hu).2 ((j.injective he') ▸ hv)
    · intro h
      obtain ⟨hi,hn⟩ := Finset.mem_sdiff.mp h
      exact Finset.mem_map.mpr ⟨⟨i,hi⟩,Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ _,fun ha => hn (Finset.mem_map.mpr ⟨⟨i,hi⟩,ha,rfl⟩)⟩,rfl⟩
  have hCut : (C.domRestrict P.ker).range = labelSpan (F := F) d.c K := by
    rw [range_coordinate_cut_eq_labelSpan]
    have he : (fun i : L => C (Pi.single i 1)) = fun i : L => d.c i.1 :=
      funext (output_term_column_at_single d L)
    rw [he,← hK]
    change labelSpan (F := F) (fun i : L => d.c (j i)) (Finset.univ \ A) = _
    rw [labelSpan_reindex_map]
  have hDim : finrank F lines + finrank F C.range =
      finrank F (C.domRestrict P.ker).range + Fintype.card A := by
    rw [hLineDim,hC,finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_fin,hCut,Fintype.card_coe]
    have hr := labelKernel_finrank d.c K
    have hSum : finrank F Y + finrank F (labelKernel d.c K) = A.card := hRank.trans (Finset.card_map j)
    omega
  have hpU : p ∈ (zornTangentColumns p z).mulVecLin.range := by
    refine ⟨![1,0],?_⟩
    change (zornTangentColumns p z).mulVec ![1,0] = _
    rw [nullPlaneColumns_mulVec]
    simp
  have hzU : z ∈ (zornTangentColumns p z).mulVecLin.range := by
    refine ⟨![0,1],?_⟩
    change (zornTangentColumns p z).mulVec ![0,1] = _
    rw [nullPlaneColumns_mulVec]
    simp
  have hSub (x : Vec 8 F) (hx : x ∈ (zornTangentColumns p z).mulVecLin.range) : activeLabels d x ⊆ K := by
    intro i hi
    change i ∈ L \ A.map (Function.Embedding.subtype fun i => i ∈ L)
    rw [← hSupp]
    exact (mem_subspaceSupport _ _ _).mpr ⟨x,hx,(mem_activeLabels _ _ _).mp hi⟩
  have hOrth (u : A → F) (hu : u ∈ lines) : C (J (Δ u)) ∈ (C.domRestrict P.ker).range := by
    obtain ⟨y,hy⟩ := hu
    have hyK := hY u y hy
    have hD : J (Δ u) = termDiagonal (fun i : L => dot (d.a i.1) q) (B y) := by
      rw [hy]
      funext i
      by_cases hi : i ∈ A
      · change J (Δ u) i = dot (d.a i.1) q * J u i
        rw [termEmbedding_apply,dite_eq_left hi,termEmbedding_apply,dite_eq_left hi]
        rfl
      · change J (Δ u) i = dot (d.a i.1) q * J u i
        rw [termEmbedding_apply,dite_eq_right hi,termEmbedding_apply,dite_eq_right hi,mul_zero]
    rw [hD,show C (termDiagonal _ (B y)) = zorn q y from LinearMap.congr_fun hQfact y]
    rw [hCut,← Subspace.dualAnnihilator_dualCoannihilator_eq (W := labelSpan (F := F) d.c K)]
    apply (Submodule.mem_dualCoannihilator _).mpr
    intro f hf
    let v := (termCoordinateDual (F := F) (ι := Fin 8)).symm f
    have hv : dotLinear v = f := by
      rw [← term_coordinate_dual_eq_dot]
      exact LinearEquiv.apply_symm_apply termCoordinateDual f
    have hvK : v ∈ labelKernel d.c K := by
      apply (mem_labelKernel _ _ _).mpr
      intro i hi
      rw [Submodule.mem_dualAnnihilator] at hf
      have he := hf _ (Submodule.subset_span ⟨i,hi,rfl⟩)
      rw [← hv] at he
      change dot v (d.c i) = 0 at he
      simpa only [dot,mul_comm] using he
    have h := zorn_pencil_opposing_kernels_contract_zero d p z hp hSep hp0 hz0 hpz K
      (hSub p hpU) (hSub z hzU) q y v hyK hvK
    rw [← hv]
    change dot v (zorn q y) = 0
    simpa only [dot,mul_comm] using h
  have hImage := gale_coordinate_image_of_opposing_orthogonality B C A Δ hOrth hDim
  intro g f
  exact gale_coordinate_weighted_pairing_zero_of_image B C A _ hWeights hImage g f

end OctonionRank
