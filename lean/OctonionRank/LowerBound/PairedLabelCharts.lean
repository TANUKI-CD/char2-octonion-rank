import OctonionRank.LowerBound.PairedFrameNormalization
import OctonionRank.LowerBound.ReducibleCommonPairs

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

theorem root_pair_chart_fin_five {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (D A B : Finset ι) (root : ι → κ) (hD : D.card = 10)
    (hPair : ∀ j ∈ D, (rootPair D A B root j).card = 2) :
    ∃ e : Fin 5 × Fin 2 ≃ D, ∀ i : Fin 5,
      rootPair D A B root (e (i,0)).1 = {(e (i,0)).1,(e (i,1)).1} := by
  classical
  let I := D.image (rootPair D A B root)
  obtain ⟨hI,c,hc⟩ := root_pair_index_chart D A B root hD hPair
  let g : Fin 5 ≃ I := (Fintype.equivFinOfCardEq hI).symm
  let e := (Equiv.prodCongr g (Equiv.refl (Fin 2))).trans c
  refine ⟨e,fun i => ?_⟩
  have hMem (k : Fin 2) : (e (i,k)).1 ∈ (g i).1 := hc (g i) k
  obtain ⟨j,hj,hjEq⟩ := Finset.mem_image.mp (g i).2
  have hClass := (Finset.mem_filter.mp (hjEq.symm ▸ hMem 0)).2
  have he : rootPair D A B root (e (i,0)).1 = (g i).1 := by
    rw [← hjEq]
    unfold rootPair
    rw [hClass]
  rw [he]
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hMem 0
    · obtain rfl := Finset.mem_singleton.mp hx
      exact hMem 1
  · have hNe : (e (i,0)).1 ≠ (e (i,1)).1 := fun hh => by
      have hi := congrArg Prod.snd (e.injective (Subtype.ext hh))
      exact (show (0 : Fin 2) ≠ 1 by decide) hi
    rw [← hjEq,hPair j hj,Finset.card_pair hNe]

theorem chart_pair_membership {ι : Type*} [DecidableEq ι] (D : Finset ι)
    (e : Fin 5 × Fin 2 ≃ D) (i j : Fin 5) (k : Fin 2) :
    (e (j,k)).1 ∈ ({(e (i,0)).1,(e (i,1)).1} : Finset ι) ↔ j = i := by
  constructor
  · intro h
    rcases Finset.mem_insert.mp h with h | h
    · exact congrArg Prod.fst (e.injective (Subtype.ext h))
    · exact congrArg Prod.fst (e.injective (Subtype.ext (Finset.mem_singleton.mp h)))
  · rintro rfl
    fin_cases k <;> simp

theorem normalized_frame_from_label_chart
    (P : Submodule F (Vec 8 F)) (hP : finrank F P = 2)
    (D : Finset (Fin 18)) (e : Fin 5 × Fin 2 ≃ D)
    (v : Fin 18 → Vec 8 F)
    (hFull : finrank F (labelSpan (F := F) v D) = 7)
    (hErase : ∀ i ∈ D, finrank F (labelSpan (F := F) v (D.erase i)) = 7)
    (hPair : ∀ i : Fin 5, finrank F (labelSpan (F := F) v (D \ {(e (i,0)).1,(e (i,1)).1})) = 6)
    (hFive : ∀ S : Finset (Fin 18), S.card = 5 → finrank F (labelSpan (F := F) v S) = 5)
    (hRoot : ∀ i : Fin 5, ∃ u : P, u ≠ 0 ∧ ∀ j : Fin 5, ∀ k : Fin 2,
      zornPolar (v (e (j,k)).1) u.1 = 0 ↔ j = i) :
    ∃ frame : ZornNormalizedPairFrame P, ∃ s : Fin 5 × Fin 2 → F, (∀ i, s i ≠ 0) ∧
      (∀ i : Fin 5, s (i,0) = 1) ∧ ∀ k, frame.columns k = s k • v (e k).1 := by
  classical
  let f (k : Fin 5 × Fin 2) := (e k).1
  have hf : Function.Injective f := fun _ _ he => e.injective (Subtype.ext he)
  have hUniv : Finset.univ.image f = D := by
    have h := image_complement_under_label_chart D e (∅ : Finset (Fin 5 × Fin 2))
    simpa [f] using h
  apply normalize_pair_frame_from_roots P hP (fun k => v (f k)) _ _ _ _ hRoot
  · rw [← label_span_univ_eq_range_span,label_span_of_reindexed_columns,hUniv,hFull]
  · intro i
    rw [label_span_of_reindexed_columns,← Finset.sdiff_singleton_eq_erase,
      image_complement_under_label_chart D e,Finset.image_singleton,Finset.sdiff_singleton_eq_erase]
    exact hErase _ (e i).2
  · intro i
    rw [label_span_of_reindexed_columns,image_complement_under_label_chart D e,Finset.image_insert,Finset.image_singleton]
    exact hPair i
  · intro S hS
    have hCard := Finset.card_image_of_injective S hf
    have h := label_independent_of_five_wise v hFive (S.image f) (by rw [hCard]; omega)
    apply (linearIndependent_labelSpan_card (fun k => v (f k)) S).mpr
    rw [label_span_of_reindexed_columns,← hCard]
    exact (linearIndependent_labelSpan_card v (S.image f)).mp h

theorem every_single_erasure_preserves_rank_of_paired_chart
    (D : Finset (Fin 18)) (e : Fin 5 × Fin 2 ≃ D) (hD : D.card = 10)
    (v : Fin 18 → Vec 8 F)
    (hFull : finrank F (labelSpan (F := F) v D) = 7)
    (hPair : ∀ i : Fin 5, finrank F (labelSpan (F := F) v (D \ {(e (i,0)).1,(e (i,1)).1})) = 6)
    (hFive : ∀ S : Finset (Fin 18), S.card = 5 → finrank F (labelSpan (F := F) v S) = 5) :
    ∀ i ∈ D, finrank F (labelSpan (F := F) v (D.erase i)) = 7 := by
  let P (i : Fin 5) : Finset (Fin 18) := {(e (i,0)).1,(e (i,1)).1}
  have hSub (i : Fin 5) : P i ⊆ D := by
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact (e (i,0)).2
    · obtain rfl := Finset.mem_singleton.mp hk
      exact (e (i,1)).2
  have hDis (i j : Fin 5) (hij : i ≠ j) : Disjoint (P i) (P j) := by
    apply Finset.disjoint_left.mpr
    intro k hk hj
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact hij ((chart_pair_membership D e j i 0).mp hj)
    · obtain rfl := Finset.mem_singleton.mp hk
      exact hij ((chart_pair_membership D e j i 1).mp hj)
  have hCard (i : Fin 5) : (P i).card = 2 := Finset.card_pair (fun he => by
    have h := congrArg Prod.snd (e.injective (Subtype.ext he))
    exact (show (0 : Fin 2) ≠ 1 by decide) h)
  exact rank_seven_no_essential_labels_from_three_pairs v D (P 0) (P 1) (P 2) hD (hSub 0) (hSub 1) (hSub 2)
    (hDis 0 1 (by decide)) (hDis 0 2 (by decide)) (hDis 1 2 (by decide))
    (hCard 0) (hCard 1) (hCard 2) hFull (hPair 0) (hPair 1) (hPair 2)
    (fun S _ hS => (hFive S hS).ge)

end OctonionRank
