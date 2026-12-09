import OctonionRank.LowerBound.PairedGaleRows
import OctonionRank.LowerBound.PairCombinationRank

namespace OctonionRank

open Module
open scoped Classical

variable {F V X Y ι κ : Type*} [Field F] [AddCommGroup V] [Module F V]

theorem finrank_composite_add_contained_kernel [AddCommGroup X] [Module F X] [Module.Finite F X]
    [AddCommGroup Y] [Module F Y]
    (I : X →ₗ[F] Y) (C : Y →ₗ[F] V) (hI : Function.Injective I) (hK : C.ker ≤ I.range) :
    finrank F (C.comp I).range + finrank F C.ker = finrank F X := by
  let f : (C.comp I).ker →ₗ[F] C.ker := {
    toFun u := ⟨I u.1,u.2⟩
    map_add' u v := Subtype.ext (map_add I u.1 v.1)
    map_smul' s u := Subtype.ext (map_smul I s u.1) }
  have hf : Function.Bijective f := by
    constructor
    · intro u v h
      exact Subtype.ext (hI (congrArg (fun a : C.ker => a.1) h))
    · intro v
      obtain ⟨u,hu⟩ := hK v.2
      refine ⟨⟨u,?_⟩,Subtype.ext hu⟩
      change C (I u) = 0
      rw [hu]
      exact v.2
  have hEquiv := (LinearEquiv.ofBijective f hf).finrank_eq
  have hDim := (C.comp I).finrank_range_add_finrank_ker
  rwa [hEquiv] at hDim

noncomputable def pairCoordinateEmbedding (e : κ × Fin 2 ≃ ι) (r : κ → F) :
    (κ → F) →ₗ[F] (ι → F) where
  toFun x j := if (e.symm j).2 = 0 then r (e.symm j).1 * x (e.symm j).1 else x (e.symm j).1
  map_add' x y := by
    funext j
    by_cases h : (e.symm j).2 = 0 <;> simp [h,mul_add]
  map_smul' s x := by
    funext j
    by_cases h : (e.symm j).2 = 0 <;> simp [h,mul_left_comm]

theorem pair_coordinate_embedding_apply_zero (e : κ × Fin 2 ≃ ι) (r x : κ → F) (i : κ) :
    pairCoordinateEmbedding e r x (e (i,0)) = r i * x i := by
  simp [pairCoordinateEmbedding]

theorem pair_coordinate_embedding_apply_one (e : κ × Fin 2 ≃ ι) (r x : κ → F) (i : κ) :
    pairCoordinateEmbedding e r x (e (i,1)) = x i := by
  simp [pairCoordinateEmbedding]

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem paired_gale_canonical_combination_rank
    (C : (ι → F) →ₗ[F] V) (e : κ × Fin 2 ≃ ι) (hι : Fintype.card ι = 10) (hκ : Fintype.card κ = 5)
    (hFull : finrank F C.range = 7) (hNonzero : ∀ j, galeEvaluation C.ker j ≠ 0)
    (hPair : ∀ i : κ, finrank F (labelSpan (F := F) (galeEvaluation C.ker) {e (i,0),e (i,1)}) = 1) :
    ∃ r : κ → F, (∀ i, r i ≠ 0) ∧
      (∀ x ∈ C.ker, ∀ i, x (e (i,0)) = r i * x (e (i,1))) ∧
      finrank F (Submodule.span F (Set.range (fun i =>
        r i • C (Pi.single (e (i,0)) 1) + C (Pi.single (e (i,1)) 1)))) = 2 := by
  classical
  let g := galeEvaluation C.ker
  have hRatio (i : κ) : ∃ r : F, r ≠ 0 ∧ g (e (i,0)) = r • g (e (i,1)) := by
    let R := labelSpan (F := F) g {e (i,0),e (i,1)}
    have he : Submodule.span F {g (e (i,1))} = R := by
      apply Submodule.eq_of_le_of_finrank_le
      · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
          (Submodule.subset_span ⟨e (i,1),by simp,rfl⟩))
      · have hDim : finrank F R = 1 := hPair i
        rw [hDim,finrank_span_singleton (hNonzero _)]
    have hMem : g (e (i,0)) ∈ Submodule.span F {g (e (i,1))} :=
      he.symm ▸ (show g (e (i,0)) ∈ R from Submodule.subset_span ⟨e (i,0),by simp,rfl⟩)
    obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp hMem
    refine ⟨r,fun h => hNonzero (e (i,0)) ?_,hr.symm⟩
    rw [h,zero_smul] at hr
    exact hr.symm
  choose r hr h using hRatio
  have hRel (x : ι → F) (hx : x ∈ C.ker) (i : κ) : x (e (i,0)) = r i * x (e (i,1)) :=
    LinearMap.congr_fun (h i) ⟨x,hx⟩
  refine ⟨r,hr,hRel,?_⟩
  let I := pairCoordinateEmbedding e r
  have hI : Function.Injective I := by
    intro u v he
    funext i
    have hh := congrFun he (e (i,1))
    simpa only [I,pair_coordinate_embedding_apply_one] using hh
  have hK : C.ker ≤ I.range := by
    intro x hx
    refine ⟨fun i => x (e (i,1)),?_⟩
    funext j
    obtain ⟨⟨i,k⟩,rfl⟩ := e.surjective j
    fin_cases k
    · exact (pair_coordinate_embedding_apply_zero e r _ i).trans (hRel x hx i).symm
    · exact pair_coordinate_embedding_apply_one e r _ i
  have hKerDim := C.finrank_range_add_finrank_ker
  rw [hFull,Module.finrank_fintype_fun_eq_card,hι] at hKerDim
  have hDim := finrank_composite_add_contained_kernel I C hI hK
  rw [Module.finrank_fintype_fun_eq_card,hκ] at hDim
  have hCol (i : κ) : I (Pi.single i 1) =
      r i • Pi.single (e (i,0)) 1 + Pi.single (e (i,1)) 1 := by
    let std : κ → F := Pi.single i 1
    funext j
    obtain ⟨⟨k,b⟩,rfl⟩ := e.surjective j
    fin_cases b
    · change I std (e (k,0)) =
        (r i • Pi.single (e (i,0)) 1 + Pi.single (e (i,1)) 1 : ι → F) (e (k,0))
      have h₀ : I std (e (k,0)) = r k * std k :=
        pair_coordinate_embedding_apply_zero e r std k
      rw [h₀]
      by_cases he : k = i <;> simp [std,he,e.injective.eq_iff]
    · change I std (e (k,1)) =
        (r i • Pi.single (e (i,0)) 1 + Pi.single (e (i,1)) 1 : ι → F) (e (k,1))
      have h₁ : I std (e (k,1)) = std k :=
        pair_coordinate_embedding_apply_one e r std k
      rw [h₁]
      by_cases he : k = i <;> simp [std,he,e.injective.eq_iff]
  let A (i : κ) := r i • C (Pi.single (e (i,0)) 1) + C (Pi.single (e (i,1)) 1)
  have hA (i : κ) : (C.comp I) (Pi.single i 1) = A i := by
    change C (I (Pi.single i 1)) = _
    rw [hCol,map_add,map_smul]
  have he : (C.comp I).range = Submodule.span F (Set.range A) := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      rw [linearMap_as_sum_columns (C.comp I) x]
      apply Submodule.sum_mem
      intro i _
      rw [hA]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact ⟨Pi.single i 1,hA i⟩
  rw [he] at hDim
  change finrank F (Submodule.span F (Set.range A)) = 2
  omega

omit [DecidableEq κ] in
theorem paired_quotient_directions_independent [Module.Finite F V]
    (C : (ι → F) →ₗ[F] V) (e : κ × Fin 2 ≃ ι) (r : κ → F)
    (hκ : Fintype.card κ = 5) (hC : finrank F C.range = 7) :
    let U := Submodule.span F (Set.range (fun i =>
      r i • C (Pi.single (e (i,0)) 1) + C (Pi.single (e (i,1)) 1)))
    finrank F U = 2 → LinearIndependent F (fun i => U.mkQ (C (Pi.single (e (i,0)) 1))) := by
  classical
  dsimp only
  let u (i : κ) := C (Pi.single (e (i,0)) 1)
  let v (i : κ) := C (Pi.single (e (i,1)) 1)
  let U := Submodule.span F (Set.range (fun i => r i • u i + v i))
  let Q := Submodule.span F (Set.range (fun i => U.mkQ (u i)))
  intro hU
  change finrank F U = 2 at hU
  have hIn : U ≤ C.range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (LinearMap.mem_range_self _ _)) (LinearMap.mem_range_self _ _)
  have hv (i : κ) : U.mkQ (v i) = -(r i • U.mkQ (u i)) := by
    have hMem : r i • u i + v i ∈ U := Submodule.subset_span ⟨i,rfl⟩
    have hK : U.mkQ (r i • u i + v i) = 0 := by
      simpa only [← LinearMap.mem_ker,Submodule.ker_mkQ] using hMem
    rw [map_add,map_smul,add_comm] at hK
    exact eq_neg_of_add_eq_zero_left hK
  have hMap : C.range.map U.mkQ = Q := by
    apply le_antisymm
    · rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
      rw [linearMap_as_sum_columns C x,map_sum]
      apply Submodule.sum_mem
      intro j _
      rw [map_smul]
      apply Submodule.smul_mem
      obtain ⟨⟨i,k⟩,rfl⟩ := e.surjective j
      fin_cases k
      · exact Submodule.subset_span ⟨i,rfl⟩
      · change U.mkQ (v i) ∈ Q
        rw [hv]
        exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩))
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact ⟨u i,LinearMap.mem_range_self _ _,rfl⟩
  have hRank := finrank_of_submodule_and_quotient_image U C.range
  rw [inf_eq_right.mpr hIn,hMap,hU,hC] at hRank
  apply linearIndependent_iff_card_eq_finrank_span.mpr
  change Fintype.card κ = finrank F Q
  omega

theorem five_weighted_pair_combinations_at_most_one_mismatch [Module.Finite F V]
    (C : (ι → F) →ₗ[F] V) (e : Fin 5 × Fin 2 ≃ ι) (r s : Fin 5 → F)
    (hC : finrank F C.range = 7) :
    let x (i : Fin 5) := C (Pi.single (e (i,0)) 1)
    let y (i : Fin 5) := C (Pi.single (e (i,1)) 1)
    let U := Submodule.span F (Set.range (fun i => r i • x i + y i))
    let a (i : Fin 5) := x i + s i • y i
    finrank F U = 2 →
    (∀ i, a i ≠ 0) →
    (∀ i j : Fin 5, i ≠ j → finrank F (Submodule.span F ({a i,a j} : Set V)) = 2) →
    finrank F (Submodule.span F (Set.range a)) ≤ 3 →
    (Finset.univ.filter (fun i => s i * r i ≠ 1)).card ≤ 1 ∧
      (∀ i, a i ∈ U ↔ s i * r i = 1) := by
  classical
  dsimp only
  intro hU hNZ hPair hFull
  let x (i : Fin 5) := C (Pi.single (e (i,0)) 1)
  let y (i : Fin 5) := C (Pi.single (e (i,1)) 1)
  let U := Submodule.span F (Set.range (fun i => r i • x i + y i))
  let a (i : Fin 5) := x i + s i • y i
  let J := Finset.univ.filter (fun i => s i * r i ≠ 1)
  have hDir : LinearIndependent F (fun i => U.mkQ (x i)) := paired_quotient_directions_independent C e r
    (Fintype.card_fin 5) hC hU
  have hProj (i : Fin 5) : U.mkQ (a i) = (1-s i*r i) • U.mkQ (x i) := by
    have hMem : r i • x i + y i ∈ U := Submodule.subset_span ⟨i,rfl⟩
    have hK : U.mkQ (r i • x i + y i) = 0 := by
      simpa only [← LinearMap.mem_ker,Submodule.ker_mkQ] using hMem
    rw [map_add,map_smul,add_comm] at hK
    have hy : U.mkQ (y i) = -(r i • U.mkQ (x i)) := eq_neg_of_add_eq_zero_left hK
    change U.mkQ (x i + s i • y i) = _
    rw [map_add,map_smul,hy,smul_neg,smul_smul,sub_smul,one_smul,sub_eq_add_neg]
  have hOut (i : Fin 5) : i ∈ J ↔ a i ∉ U := by
    have hMem : a i ∈ U ↔ U.mkQ (a i) = 0 := by
      rw [← LinearMap.mem_ker,Submodule.ker_mkQ]
    rw [hMem,hProj]
    rw [smul_eq_zero,or_iff_left (hDir.ne_zero i),sub_eq_zero]
    simp only [J,Finset.mem_filter,Finset.mem_univ,true_and,ne_comm]
  have hLI : LinearIndependent F (fun i : J => U.mkQ (a i.1)) := by
    let t (i : J) : Fˣ := Units.mk0 (1-s i.1*r i.1) (sub_ne_zero.mpr (Ne.symm (Finset.mem_filter.mp i.2).2))
    have hSub := hDir.comp (fun i : J => i.1) Subtype.val_injective
    have hh := hSub.units_smul t
    change LinearIndependent F (fun i : J => (t i : F) • U.mkQ (x i.1)) at hh
    convert hh using 1
    funext i
    exact hProj i.1
  refine ⟨at_most_one_combination_outside_of_span_rank_le_three U a J hOut hLI hNZ hPair hFull,?_⟩
  intro i
  have h := not_congr (hOut i)
  symm
  simpa [J] using h

end OctonionRank
