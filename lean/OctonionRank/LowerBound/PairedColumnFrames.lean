import OctonionRank.LowerBound.PairGaleNormalization

namespace OctonionRank

open Module
open scoped Classical

variable {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V] [Fintype ι] [DecidableEq ι]

theorem linear_combination_injective_on_independent_labels
    (v : ι → V) (S : Finset ι) (hLI : LinearIndependent F (fun i : S => v i.1))
    (x : ι → F) (hSupport : ∀ i ∉ S, x i = 0)
    (hZero : Fintype.linearCombination F v x = 0) :
    x = 0 := by
  have hSum : (∑ i : S, x i.1 • v i.1) = 0 := by
    rw [Finset.sum_coe_sort S (fun i => x i • v i),Finset.sum_subset (Finset.subset_univ S)
      (fun i _ hi => by rw [hSupport i hi,zero_smul])]
    exact hZero
  funext i
  by_cases hi : i ∈ S
  · exact Fintype.linearIndependent_iff.mp hLI _ hSum ⟨i,hi⟩
  · exact hSupport i hi

theorem pair_combinations_nonzero_and_two_independent
    (v : Fin 5 × Fin 2 → V)
    (hSmall : ∀ S : Finset (Fin 5 × Fin 2), S.card ≤ 4 → LinearIndependent F (fun i : S => v i.1))
    (r s : Fin 5 → F) (hNonzero : ∀ i, r i ≠ 0 ∨ s i ≠ 0) :
    let w (i : Fin 5) := r i • v (i,0) + s i • v (i,1)
    (∀ i, w i ≠ 0) ∧
    (∀ i j, i ≠ j → finrank F (Submodule.span F ({w i,w j} : Set V)) = 2) := by
  let w (i : Fin 5) := r i • v (i,0) + s i • v (i,1)
  let x (i : Fin 5) : (Fin 5 × Fin 2) → F :=
    r i • Pi.single (i,0) 1 + s i • Pi.single (i,1) 1
  let C := Fintype.linearCombination F v
  let P (i : Fin 5) : Finset (Fin 5 × Fin 2) := {(i,0),(i,1)}
  have hC (i : Fin 5) : C (x i) = w i := by
    change C (r i • Pi.single (i,0) 1 + s i • Pi.single (i,1) 1) = _
    rw [map_add,map_smul,map_smul]
    simp [C,w]
  have hOut (i : Fin 5) (j : Fin 5 × Fin 2) (hj : j ∉ P i) : x i j = 0 := by
    have h₀ : j ≠ (i,0) := fun h => hj (h.symm ▸ Finset.mem_insert_self _ _)
    have h₁ : j ≠ (i,1) := fun h => hj (h.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    simp [x,Pi.single_eq_of_ne h₀,Pi.single_eq_of_ne h₁]
  have hX (i : Fin 5) : x i (i,0) = r i ∧ x i (i,1) = s i := by
    simp [x]
  have hX0 (i : Fin 5) : x i ≠ 0 := by
    intro he
    exact (hNonzero i).elim (fun h => h ((hX i).1.symm.trans (congrFun he _)))
      (fun h => h ((hX i).2.symm.trans (congrFun he _)))
  have hCard (i : Fin 5) : (P i).card = 2 := by simp [P]
  have hW0 (i : Fin 5) : w i ≠ 0 := by
    intro he
    apply hX0 i
    exact linear_combination_injective_on_independent_labels v (P i) (hSmall _ (by rw [hCard]; decide))
      (x i) (hOut i) ((hC i).trans he)
  refine ⟨hW0,fun i j hij => ?_⟩
  have hLI : LinearIndependent F (![w i,w j] : Fin 2 → V) := by
    rw [linearIndependent_fin2]
    refine ⟨hW0 j,fun t he => ?_⟩
    change t • w j = w i at he
    let S := P i ∪ P j
    have hSize : S.card ≤ 4 := by
      have h := Finset.card_union_le (P i) (P j)
      rw [hCard,hCard] at h
      exact h
    have hZero : C (x i - t • x j) = 0 := by rw [map_sub,map_smul,hC,hC,← he,sub_self]
    have hCoeff := linear_combination_injective_on_independent_labels v S (hSmall _ hSize)
      (x i - t • x j) (fun k hk => by
        have hn := Finset.notMem_union.mp hk
        change x i k - t * x j k = 0
        rw [hOut i k hn.1,hOut j k hn.2,mul_zero,sub_self]) hZero
    have hLocal (k : Fin 2) : x i (i,k) = 0 := by
      have hn : (i,k) ∉ P j := by
        fin_cases k <;> simp [P,hij]
      have hh := congrFun hCoeff (i,k)
      change x i (i,k) - t * x j (i,k) = 0 at hh
      rwa [hOut j (i,k) hn,mul_zero,sub_zero] at hh
    exact (hNonzero i).elim (fun h => h ((hX i).1.symm.trans (hLocal 0)))
      (fun h => h ((hX i).2.symm.trans (hLocal 1)))
  have hRange : Set.range (![w i,w j] : Fin 2 → V) = {w i,w j} := by
    ext u
    simp [or_comm]
  rw [← hRange,finrank_span_eq_card hLI,Fintype.card_fin]

theorem five_pair_frames_have_rank_two_canonical_combinations
    (v : Fin 5 × Fin 2 → V)
    (hFull : finrank F (Submodule.span F (Set.range v)) = 7)
    (hErase : ∀ i, finrank F (labelSpan (F := F) v (Finset.univ.erase i)) = 7)
    (hPairs : ∀ i : Fin 5, finrank F (labelSpan (F := F) v (Finset.univ \ {(i,0),(i,1)})) = 6) :
    ∃ r : Fin 5 → F, (∀ i, r i ≠ 0) ∧
      finrank F (Submodule.span F (Set.range (fun i => r i • v (i,0) + v (i,1)))) = 2 := by
  let C := Fintype.linearCombination F v
  have hCol : (fun i : Fin 5 × Fin 2 => C (Pi.single i 1)) = v := by
    funext i
    simp [C]
  have hEq : C.range = Submodule.span F (Set.range v) := Fintype.range_linearCombination F v
  have hC : finrank F C.range = 7 := hEq ▸ hFull
  have hNZ (i : Fin 5 × Fin 2) : galeEvaluation C.ker i ≠ 0 := by
    intro hn
    have h := gale_row_rank_add_column_rank_after_cut C {i}
    have hCut : finrank F (labelSpan (F := F) v (Finset.univ \ {i})) = 7 := by
      rw [Finset.sdiff_singleton_eq_erase]
      exact hErase i
    rw [hCol,hC,Finset.card_singleton,hCut] at h
    have he : labelSpan (F := F) (galeEvaluation C.ker) {i} = ⊥ := by
      rw [labelSpan,Finset.coe_singleton,Set.image_singleton,hn,Submodule.span_zero_singleton]
    rw [he,finrank_bot] at h
    omega
  have hRows (i : Fin 5) : finrank F (labelSpan (F := F) (galeEvaluation C.ker) {(i,0),(i,1)}) = 1 := by
    apply gale_pair_rank_one_of_full_seven_and_cut_six C _ hC (by simp)
    rw [hCol]
    exact hPairs i
  obtain ⟨r,hr,_,hSpan⟩ := paired_gale_canonical_combination_rank C (Equiv.refl _)
    (by decide) (Fintype.card_fin 5) hC hNZ hRows
  simp only [Equiv.refl_apply] at hSpan
  change finrank F (Submodule.span F (Set.range (fun i : Fin 5 =>
    r i • (fun j : Fin 5 × Fin 2 => C (Pi.single j 1)) (i,0) +
      (fun j : Fin 5 × Fin 2 => C (Pi.single j 1)) (i,1)))) = 2 at hSpan
  rw [hCol] at hSpan
  exact ⟨r,hr,hSpan⟩

theorem weighted_pair_frame_has_at_most_one_mismatch [Module.Finite F V]
    (v : Fin 5 × Fin 2 → V) (r s : Fin 5 → F)
    (hFull : finrank F (Submodule.span F (Set.range v)) = 7)
    (hSmall : ∀ S : Finset (Fin 5 × Fin 2), S.card ≤ 4 → LinearIndependent F (fun i : S => v i.1))
    (hCanon : finrank F (Submodule.span F (Set.range (fun i => r i • v (i,0) + v (i,1)))) = 2)
    (hWeighted : finrank F (Submodule.span F (Set.range (fun i => v (i,0) + s i • v (i,1)))) ≤ 3) :
    (Finset.univ.filter (fun i => s i * r i ≠ 1)).card ≤ 1 ∧
      (∀ i, v (i,0) + s i • v (i,1) ∈ Submodule.span F (Set.range (fun i => r i • v (i,0) + v (i,1))) ↔
        s i * r i = 1) := by
  let C := Fintype.linearCombination F v
  have hC : finrank F C.range = 7 := by
    change finrank F (Fintype.linearCombination F v).range = 7
    rw [Fintype.range_linearCombination,hFull]
  have h := five_weighted_pair_combinations_at_most_one_mismatch C (Equiv.refl _) r s hC
  let col (i : Fin 5 × Fin 2) := C (Pi.single i 1)
  have hCol : col = v := by
    funext i
    simp [col,C]
  let a (g : Fin 5 × Fin 2 → V) (i : Fin 5) := g (i,0) + s i • g (i,1)
  let U (g : Fin 5 × Fin 2 → V) := Submodule.span F (Set.range (fun i => r i • g (i,0) + g (i,1)))
  change finrank F (U col) = 2 →
    (∀ i, a col i ≠ 0) →
    (∀ i j, i ≠ j → finrank F (Submodule.span F ({a col i,a col j} : Set V)) = 2) →
    finrank F (Submodule.span F (Set.range (a col))) ≤ 3 →
    (Finset.univ.filter (fun i => s i * r i ≠ 1)).card ≤ 1 ∧
      (∀ i, a col i ∈ U col ↔ s i * r i = 1) at h
  rw [hCol] at h
  obtain ⟨hNZ,hLI⟩ := pair_combinations_nonzero_and_two_independent v hSmall (fun _ => 1) s
    (fun _ => Or.inl one_ne_zero)
  refine h hCanon (fun i => ?_) (fun i j hij => ?_) hWeighted
  · simpa [a] using hNZ i
  · have he := hLI i j hij
    change finrank F (Submodule.span F
      ({(1 : F) • v (i,0) + s i • v (i,1),(1 : F) • v (j,0) + s j • v (j,1)} : Set V)) = 2 at he
    rw [one_smul,one_smul] at he
    exact he

end OctonionRank
