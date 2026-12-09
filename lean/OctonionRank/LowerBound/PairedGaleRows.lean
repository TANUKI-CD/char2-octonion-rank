import OctonionRank.LowerBound.GaleCoordinateCut
import OctonionRank.LowerBound.GaleDimensions

namespace OctonionRank

open Module

variable {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V]
variable [Fintype ι] [DecidableEq ι]

theorem gale_row_rank_add_column_rank_after_cut
    (C : (ι → F) →ₗ[F] V) (A : Finset ι) :
    finrank F (labelSpan (F := F) (fun i => C (Pi.single i 1)) (Finset.univ \ A)) + A.card =
      finrank F C.range + finrank F (labelSpan (F := F) (galeEvaluation C.ker) A) := by
  classical
  let P := termProjection (F := F) A
  have hSurj : Function.Surjective P := by
    intro u
    refine ⟨termEmbedding A u,?_⟩
    funext a
    change termEmbedding A u a.1 = u a
    rw [termEmbedding_apply,dite_eq_left a.2]
  have hCut := rank_after_coordinate_cut C P hSurj
  have hRow := finrank_pi_rows_eq_finrank_range (P.domRestrict C.ker)
  have hRange : Set.range (fun i : A => galeEvaluation C.ker i.1) =
      (galeEvaluation C.ker) '' (A : Set ι) := by
    ext x
    exact ⟨fun ⟨i,hi⟩ => ⟨i.1,i.2,hi⟩,fun ⟨i,hi,h⟩ => ⟨⟨i,hi⟩,h⟩⟩
  change finrank F (Submodule.span F (Set.range (fun i : A => galeEvaluation C.ker i.1))) =
    finrank F (P.domRestrict C.ker).range at hRow
  rw [hRange,← labelSpan] at hRow
  change finrank F (C.domRestrict P.ker).range + finrank F (A → F) =
    finrank F C.range + finrank F (P.domRestrict C.ker).range at hCut
  rw [range_coordinate_cut_eq_labelSpan C A,Module.finrank_fintype_fun_eq_card,Fintype.card_coe,← hRow] at hCut
  exact hCut

theorem gale_pair_rank_one_of_full_seven_and_cut_six
    (C : (ι → F) →ₗ[F] V) (A : Finset ι) (hFull : finrank F C.range = 7) (hA : A.card = 2)
    (hCut : finrank F (labelSpan (F := F) (fun i => C (Pi.single i 1)) (Finset.univ \ A)) = 6) :
    finrank F (labelSpan (F := F) (galeEvaluation C.ker) A) = 1 := by
  have h := gale_row_rank_add_column_rank_after_cut C A
  rw [hCut,hA,hFull] at h
  omega

theorem gale_rows_of_four_columns_have_rank_ge_two
    (C : (ι → F) →ₗ[F] V) (A : Finset ι) (hFull : finrank F C.range = 7) (hA : A.card = 4)
    (hCut : 5 ≤ finrank F (labelSpan (F := F) (fun i => C (Pi.single i 1)) (Finset.univ \ A))) :
    2 ≤ finrank F (labelSpan (F := F) (galeEvaluation C.ker) A) := by
  have h := gale_row_rank_add_column_rank_after_cut C A
  rw [hA,hFull] at h
  omega

omit [Fintype ι] in
private theorem label_span_union {M : Type*} [AddCommGroup M] [Module F M]
    (u : ι → M) (A B : Finset ι) :
    labelSpan (F := F) u (A ∪ B) = labelSpan (F := F) u A ⊔ labelSpan (F := F) u B := by
  rw [labelSpan,labelSpan,labelSpan,Finset.coe_union,Set.image_union,Submodule.span_union]

theorem gale_paired_rows_nonzero_and_lines_distinct {κ : Type*} [Fintype κ] [DecidableEq κ]
    (C : (ι → F) →ₗ[F] V) (hSize : Fintype.card ι = 10) (hFull : finrank F C.range = 7)
    (P : κ → Finset ι) (hP : Fintype.card κ = 5) (hPair : ∀ i, (P i).card = 2)
    (hDis : ∀ i j, i ≠ j → Disjoint (P i) (P j)) (hCover : ∀ k, ∃ i, k ∈ P i)
    (hRows : ∀ i, finrank F (labelSpan (F := F) (galeEvaluation C.ker) (P i)) = 1)
    (hIndependent : ∀ A : Finset ι, A.card = 5 ∨ A.card = 6 →
      5 ≤ finrank F (labelSpan (F := F) (fun k => C (Pi.single k 1)) A)) :
    (∀ k, galeEvaluation C.ker k ≠ 0) ∧
      ∀ i j, i ≠ j →
        labelSpan (F := F) (galeEvaluation C.ker) (P i) ≠ labelSpan (F := F) (galeEvaluation C.ker) (P j) := by
  classical
  let g := galeEvaluation C.ker
  constructor
  · intro a ha
    obtain ⟨m,hm⟩ := hCover a
    let U := (Finset.univ : Finset κ).erase m
    have hU : U.card = 4 := by
      change (Finset.univ.erase m).card = 4
      rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,hP]
    obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp (show 1 < U.card by omega)
    have him : i ≠ m := (Finset.mem_erase.mp hi).1
    have hjm : j ≠ m := (Finset.mem_erase.mp hj).1
    let A := {a} ∪ (P i ∪ P j)
    have haDis : Disjoint ({a} : Finset ι) (P i ∪ P j) := by
      apply Finset.disjoint_left.mpr
      intro b hb he
      obtain rfl := Finset.mem_singleton.mp hb
      rcases Finset.mem_union.mp he with h | h
      · exact Finset.disjoint_left.mp (hDis m i him.symm) hm h
      · exact Finset.disjoint_left.mp (hDis m j hjm.symm) hm h
    have hA : A.card = 5 := by
      change ({a} ∪ (P i ∪ P j)).card = 5
      rw [Finset.card_union_of_disjoint haDis,Finset.card_union_of_disjoint (hDis i j hij),
        Finset.card_singleton,hPair i,hPair j]
    have hRest : (Finset.univ \ A).card = 5 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,hSize,hA]
    have hRow : finrank F (labelSpan (F := F) g A) ≤ 2 := by
      have hZero : labelSpan (F := F) g {a} = ⊥ := by
        rw [labelSpan,Finset.coe_singleton,Set.image_singleton,show g a = 0 from ha,Submodule.span_zero_singleton]
      change finrank F (labelSpan (F := F) g ({a} ∪ (P i ∪ P j))) ≤ 2
      rw [label_span_union g {a} (P i ∪ P j),hZero,bot_sup_eq,label_span_union g (P i) (P j)]
      have h := Submodule.finrank_sup_add_finrank_inf_eq
        (labelSpan (F := F) g (P i)) (labelSpan (F := F) g (P j))
      rw [show finrank F (labelSpan (F := F) g (P i)) = 1 from hRows i,
        show finrank F (labelSpan (F := F) g (P j)) = 1 from hRows j] at h
      omega
    have hCut := gale_row_rank_add_column_rank_after_cut C A
    rw [hFull,hA] at hCut
    have hInd := hIndependent (Finset.univ \ A) (Or.inl hRest)
    change finrank F (labelSpan (F := F) (fun k => C (Pi.single k 1)) (Finset.univ \ A)) + 5 =
      7 + finrank F (labelSpan (F := F) g A) at hCut
    omega
  · intro i j hij h
    let A := P i ∪ P j
    have hA : A.card = 4 := by
      change (P i ∪ P j).card = 4
      rw [Finset.card_union_of_disjoint (hDis i j hij),hPair i,hPair j]
    have hRest : (Finset.univ \ A).card = 6 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,hSize,hA]
    have hAtLeast := gale_rows_of_four_columns_have_rank_ge_two C A hFull hA
      (hIndependent (Finset.univ \ A) (Or.inr hRest))
    change labelSpan (F := F) g (P i) = labelSpan (F := F) g (P j) at h
    change 2 ≤ finrank F (labelSpan (F := F) g (P i ∪ P j)) at hAtLeast
    rw [label_span_union g (P i) (P j),h,sup_idem] at hAtLeast
    have hh : finrank F (labelSpan (F := F) g (P j)) = 1 := hRows j
    omega

theorem gale_pair_partition_recovers_rank_six_cut {κ : Type*}
    (C : (ι → F) →ₗ[F] V) (hFull : finrank F C.range = 7)
    (P : κ → Finset ι) (hPair : ∀ i, (P i).card = 2) (hCover : ∀ k, ∃ i, k ∈ P i)
    (hRows : ∀ i, finrank F (labelSpan (F := F) (galeEvaluation C.ker) (P i)) = 1)
    (hNonzero : ∀ k, galeEvaluation C.ker k ≠ 0)
    (hDistinct : ∀ i j, i ≠ j →
      labelSpan (F := F) (galeEvaluation C.ker) (P i) ≠ labelSpan (F := F) (galeEvaluation C.ker) (P j))
    (A : Finset ι) (hA : A.card = 2)
    (hCut : finrank F (labelSpan (F := F) (fun k => C (Pi.single k 1)) (Finset.univ \ A)) = 6) :
    ∃ i, A = P i := by
  classical
  let g := galeEvaluation C.ker
  have hArank : finrank F (labelSpan (F := F) g A) = 1 := gale_pair_rank_one_of_full_seven_and_cut_six C A hFull hA hCut
  have hLine (T : Finset ι) (i : ι) (hi : i ∈ T) (hDim : finrank F (labelSpan (F := F) g T) = 1) :
      Submodule.span F {g i} = labelSpan (F := F) g T := by
    have hz : g i ≠ 0 := hNonzero i
    apply Submodule.eq_of_le_of_finrank_le
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Submodule.subset_span ⟨i,hi,rfl⟩))
    · rw [hDim,finrank_span_singleton hz]
  obtain ⟨a,b,hab,hEq⟩ := Finset.card_eq_two.mp hA
  have ha : a ∈ A := by simp [hEq]
  have hb : b ∈ A := by simp [hEq]
  obtain ⟨i,hi⟩ := hCover a
  obtain ⟨j,hj⟩ := hCover b
  have hij : i = j := by
    by_contra! h
    apply hDistinct i j h
    calc
      _ = Submodule.span F {g a} := (hLine (P i) a hi (hRows i)).symm
      _ = labelSpan (F := F) g A := hLine A a ha hArank
      _ = Submodule.span F {g b} := (hLine A b hb hArank).symm
      _ = _ := hLine (P j) b hj (hRows j)
  refine ⟨i, Finset.eq_of_subset_of_card_le ?_ (by rw [hA,hPair])⟩
  intro k hk
  rw [hEq] at hk
  rcases Finset.mem_insert.mp hk with he | he
  · exact he.symm ▸ hi
  · exact (Finset.mem_singleton.mp he).symm ▸ (hij.symm ▸ hj)

end OctonionRank
