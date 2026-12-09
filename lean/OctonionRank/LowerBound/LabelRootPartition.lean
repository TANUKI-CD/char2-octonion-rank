import OctonionRank.LowerBound.EssentialLabels
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace OctonionRank

open Module
open scoped BigOperators

variable {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V] [Module.Finite F V]
variable [DecidableEq ι]

private theorem label_span_union_rank_le_add_card (v : ι → V) (A P : Finset ι) :
    finrank F (labelSpan (F := F) v (A ∪ P)) ≤ finrank F (labelSpan (F := F) v A) + P.card := by
  induction P using Finset.induction_on with
  | empty => rw [Finset.union_empty,Finset.card_empty,Nat.add_zero]
  | @insert i P hi ih =>
    rw [Finset.union_insert,labelSpan_insert,Finset.card_insert_of_notMem hi]
    have h := Submodule.finrank_sup_add_finrank_inf_eq (labelSpan (F := F) v (A ∪ P))
      (Submodule.span F {v i})
    have hOne : finrank F (Submodule.span F {v i}) ≤ 1 := by
      by_cases hv : v i = 0
      · rw [hv,Submodule.span_zero_singleton,finrank_bot]
        exact Nat.zero_le _
      · rw [finrank_span_singleton hv]
    omega

omit [Module.Finite F V] in
private theorem label_essential_of_strict_erase_drop (v : ι → V) (D : Finset ι) (i : ι) (hi : i ∈ D)
    (h : finrank F (labelSpan (F := F) v (D.erase i)) < finrank F (labelSpan (F := F) v D)) :
    v i ∉ labelSpan (F := F) v (D.erase i) := by
  intro he
  have hEq : labelSpan (F := F) v D = labelSpan (F := F) v (D.erase i) := by
    calc
      _ = labelSpan (F := F) v (insert i (D.erase i)) := congrArg (labelSpan v) (Finset.insert_erase hi).symm
      _ = _ := by
        rw [labelSpan_insert,sup_eq_left.mpr (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr he))]
  rw [hEq] at h
  omega

omit [DecidableEq ι] in
theorem singleton_root_fibers_number_even {κ : Type*} [DecidableEq κ]
    (E : Finset ι) (f : ι → κ) (hE : E.card = 6)
    (hSize : ∀ j ∈ E.image f, (E.filter (fun i => f i = j)).card ≤ 2) :
    let one := (E.image f).filter (fun j => (E.filter (fun i => f i = j)).card = 1)
    one.card = 0 ∨ 2 ≤ one.card := by
  classical
  dsimp only
  let U := E.image f
  let P := U.filter (fun j => (E.filter (fun i => f i = j)).card = 1)
  let Q := U \ P
  have hp (j : κ) (hj : j ∈ P) : (E.filter (fun i => f i = j)).card = 1 := (Finset.mem_filter.mp hj).2
  have hq (j : κ) (hj : j ∈ Q) : (E.filter (fun i => f i = j)).card = 2 := by
    obtain ⟨hU,hNotP⟩ := Finset.mem_sdiff.mp hj
    have hNonempty : (E.filter (fun i => f i = j)).Nonempty := by
      obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hU
      exact ⟨i,Finset.mem_filter.mpr ⟨hi,he⟩⟩
    have hMin := Finset.card_pos.mpr hNonempty
    have hMax := hSize j hU
    have hNe : (E.filter (fun i => f i = j)).card ≠ 1 := fun he => hNotP (Finset.mem_filter.mpr ⟨hU,he⟩)
    omega
  have hCount : E.card = ∑ j ∈ U, (E.filter (fun i => f i = j)).card :=
    Finset.card_eq_sum_card_fiberwise (fun i hi => Finset.mem_image_of_mem f hi)
  have hSub : P ⊆ U := Finset.filter_subset _ _
  rw [← Finset.sum_sdiff hSub (f := fun j : κ => (E.filter (fun i => f i = j)).card)] at hCount
  have hSumP : (∑ j ∈ P, (E.filter (fun i => f i = j)).card) = P.card := by
    rw [Finset.sum_congr rfl hp]
    simp
  have hSumQ : (∑ j ∈ Q, (E.filter (fun i => f i = j)).card) = 2 * Q.card := by
    rw [Finset.sum_congr rfl hq]
    simp [Nat.mul_comm]
  change E.card = (∑ j ∈ Q, (E.filter (fun i => f i = j)).card) +
    ∑ j ∈ P, (E.filter (fun i => f i = j)).card at hCount
  rw [hSumQ,hSumP,hE] at hCount
  change P.card = 0 ∨ 2 ≤ P.card
  omega

theorem two_label_fibers_of_rank_six_erasures {κ : Type*} [DecidableEq κ]
    (v : ι → V) (D E : Finset ι) (f : ι → κ) (hSub : E ⊆ D) (hD : D.card = 10) (hE : E.card = 6)
    (hDLow : 7 ≤ finrank F (labelSpan (F := F) v D))
    (hRest : 3 ≤ finrank F (labelSpan (F := F) v (D \ E)))
    (hEight : ∀ A ⊆ D, A.card = 8 → 6 ≤ finrank F (labelSpan (F := F) v A))
    (hSize : ∀ j ∈ E.image f, (E.filter (fun i => f i = j)).card ≤ 2)
    (hDrop : ∀ j ∈ E.image f, finrank F (labelSpan (F := F) v (D \ E.filter (fun i => f i = j))) ≤ 6) :
    finrank F (labelSpan (F := F) v D) = 7 ∧
      ∀ j ∈ E.image f, (E.filter (fun i => f i = j)).card = 2 := by
  classical
  have hSeven : finrank F (labelSpan (F := F) v D) ≤ 7 := by
    have hEraseAll (i : ι) (hi : i ∈ E) : finrank F (labelSpan (F := F) v (D.erase i)) ≤ 7 := by
      let J := E.filter fun a => f a = f i
      have hiJ : i ∈ J := Finset.mem_filter.mpr ⟨hi,rfl⟩
      have hJD : J ⊆ D := (Finset.filter_subset _ _).trans hSub
      have hEq : D.erase i = (D \ J) ∪ J.erase i := by
        ext a
        have hh : a ∈ J → a ∈ D := fun h => hJD h
        by_cases he : a ∈ J <;> by_cases ha : a = i <;> simp_all [Finset.mem_erase]
      have hJ := hSize (f i) (Finset.mem_image_of_mem f hi)
      have hErase : (J.erase i).card ≤ 1 := by
        rw [Finset.card_erase_of_mem hiJ]
        change J.card ≤ 2 at hJ
        omega
      have hBound := label_span_union_rank_le_add_card (F := F) v (D \ J) (J.erase i)
      have hDr := hDrop (f i) (Finset.mem_image_of_mem f hi)
      change finrank F (labelSpan (F := F) v (D \ J)) ≤ 6 at hDr
      rw [← hEq] at hBound
      omega
    have hUnion : (D \ E) ∪ E = D := Finset.sdiff_union_of_subset hSub
    have hDis : Disjoint (D \ E) E := Finset.disjoint_sdiff.symm
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < E.card by omega)
    have hDupper := finrank_labelSpan_le_of_erasures (F := F) v (D \ E) E 7 hDis
      ⟨i,hi⟩ (fun j hj => by rw [hUnion]; exact hEraseAll j hj) (by omega)
    rwa [hUnion] at hDupper
  refine ⟨by omega,fun j hj => ?_⟩
  have hBound := hSize j hj
  obtain ⟨i,hi,hij⟩ := Finset.mem_image.mp hj
  have hiF : i ∈ E.filter (fun a => f a = j) := Finset.mem_filter.mpr ⟨hi,hij⟩
  have hPos := Finset.card_pos.mpr (show (E.filter (fun a => f a = j)).Nonempty from ⟨i,hiF⟩)
  by_contra! hNot
  have hOne : (E.filter (fun a => f a = j)).card = 1 := by omega
  let P := (E.image f).filter (fun j => (E.filter (fun i => f i = j)).card = 1)
  have hPmem : j ∈ P := Finset.mem_filter.mpr ⟨hj,hOne⟩
  have hParity := singleton_root_fibers_number_even E f hE hSize
  change P.card = 0 ∨ 2 ≤ P.card at hParity
  have hPC := Finset.card_pos.mpr (show P.Nonempty from ⟨j,hPmem⟩)
  obtain ⟨j₁,hj₁,j₂,hj₂,hNe⟩ := Finset.one_lt_card.mp (show 1 < P.card by omega)
  obtain ⟨hj₁U,hj₁one⟩ := Finset.mem_filter.mp hj₁
  obtain ⟨hj₂U,hj₂one⟩ := Finset.mem_filter.mp hj₂
  obtain ⟨i₁,hi₁,he₁⟩ := Finset.mem_image.mp hj₁U
  obtain ⟨i₂,hi₂,he₂⟩ := Finset.mem_image.mp hj₂U
  have hDiff : i₁ ≠ i₂ := fun h => hNe (he₁.symm.trans ((congrArg f h).trans he₂))
  have hIsEssential (j : κ) (i : ι) (hj : j ∈ E.image f) (hi : i ∈ E) (he : f i = j)
      (hOne : (E.filter (fun a => f a = j)).card = 1) : v i ∉ labelSpan (F := F) v (D.erase i) := by
    have hEq : E.filter (fun a => f a = j) = {i} :=
      (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨hi,he⟩))
        (by rw [hOne,Finset.card_singleton])).symm
    have h := hDrop j hj
    rw [hEq,Finset.sdiff_singleton_eq_erase] at h
    exact label_essential_of_strict_erase_drop v D i (hSub hi) (by omega)
  let I : Finset ι := {i₁,i₂}
  have hISub : I ⊆ D := by simp [I,Finset.insert_subset_iff,hSub hi₁,hSub hi₂]
  have hI : I.card = 2 := by simp [I,hDiff]
  have hUnion : (D \ I) ∪ I = D := Finset.sdiff_union_of_subset hISub
  have hDis : Disjoint (D \ I) I := Finset.disjoint_sdiff.symm
  have hAdd := finrank_labelSpan_add_essential (F := F) v (D \ I) I hDis
    (fun i hi => by
      rw [hUnion]
      rcases Finset.mem_insert.mp hi with rfl | he
      · exact hIsEssential _ _ hj₁U hi₁ he₁ hj₁one
      · obtain rfl := Finset.mem_singleton.mp he
        exact hIsEssential _ _ hj₂U hi₂ he₂ hj₂one)
  rw [hUnion,hI] at hAdd
  have hCap := hEight (D \ I) Finset.sdiff_subset (by rw [Finset.card_sdiff_of_subset hISub,hD,hI])
  omega

theorem rank_seven_no_essential_label_with_two_disjoint_pairs
    (v : ι → V) (D P Q : Finset ι) (i : ι) (hD : D.card = 10) (hi : i ∈ D)
    (hPD : P ⊆ D) (hQD : Q ⊆ D) (hDis : Disjoint P Q) (hiP : i ∉ P) (hiQ : i ∉ Q)
    (hP : P.card = 2) (hQ : Q.card = 2)
    (hFull : finrank F (labelSpan (F := F) v D) = 7)
    (hPRank : finrank F (labelSpan (F := F) v (D \ P)) = 6)
    (hQRank : finrank F (labelSpan (F := F) v (D \ Q)) = 6)
    (hFive : ∀ S ⊆ D, S.card = 5 → 5 ≤ finrank F (labelSpan (F := F) v S)) :
    finrank F (labelSpan (F := F) v (D.erase i)) = 7 := by
  classical
  have hUpper := Submodule.finrank_mono (labelSpan_mono (F := F) v (Finset.erase_subset i D))
  have hToShow : ¬ finrank F (labelSpan (F := F) v (D.erase i)) < 7 := by
    intro h
    have hEss := label_essential_of_strict_erase_drop v D i hi (by rwa [hFull])
    let L := labelSpan (F := F) v (D \ P)
    let R := labelSpan (F := F) v (D \ Q)
    let T := D \ (P ∪ Q)
    have hUnion : (D \ P) ∪ (D \ Q) = D := by
      ext j
      constructor
      · exact fun hj => (Finset.mem_union.mp hj).elim (fun h => (Finset.mem_sdiff.mp h).1)
          (fun h => (Finset.mem_sdiff.mp h).1)
      · intro hj
        by_cases hP' : j ∈ P
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hj,Finset.disjoint_left.mp hDis hP'⟩)
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hj,hP'⟩)
    have hJoin : L ⊔ R = labelSpan (F := F) v D := by
      rw [← hUnion,labelSpan,Finset.coe_union,Set.image_union,Submodule.span_union]
      rfl
    have hInf := Submodule.finrank_sup_add_finrank_inf_eq L R
    change finrank F (L ⊔ R : Submodule F V) + finrank F (L ⊓ R : Submodule F V) =
      finrank F L + finrank F R at hInf
    have hL : finrank F L = 6 := hPRank
    have hR : finrank F R = 6 := hQRank
    rw [hJoin,hFull,hL,hR] at hInf
    have hT : labelSpan (F := F) v T ≤ L ⊓ R := by
      apply le_inf
      · exact labelSpan_mono v (fun j hj => Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hj).1,
          fun h => (Finset.mem_sdiff.mp hj).2 (Finset.mem_union_left _ h)⟩)
      · exact labelSpan_mono v (fun j hj => Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hj).1,
          fun h => (Finset.mem_sdiff.mp hj).2 (Finset.mem_union_right _ h)⟩)
    have hRankT := Submodule.finrank_mono hT
    have hiT : i ∈ T := Finset.mem_sdiff.mpr ⟨hi,fun he => (Finset.mem_union.mp he).elim hiP hiQ⟩
    have hSub : T.erase i ⊆ D.erase i := Finset.erase_subset_erase i Finset.sdiff_subset
    have hMiss : v i ∉ labelSpan (F := F) v (T.erase i) := fun h => hEss (labelSpan_mono v hSub h)
    have hDrop := Submodule.finrank_sup_span_singleton hMiss
    rw [← labelSpan_insert,Finset.insert_erase hiT] at hDrop
    have hTcard : T.card = 6 := by
      change (D \ (P ∪ Q)).card = 6
      rw [Finset.card_sdiff_of_subset (Finset.union_subset hPD hQD),Finset.card_union_of_disjoint hDis,hD,hP,hQ]
    have hFiveRank := hFive (T.erase i) (Finset.erase_subset i T |>.trans Finset.sdiff_subset)
      (by rw [Finset.card_erase_of_mem hiT,hTcard])
    omega
  omega

theorem rank_seven_no_essential_labels_from_three_pairs
    (v : ι → V) (D P Q T : Finset ι) (hD : D.card = 10)
    (hPD : P ⊆ D) (hQD : Q ⊆ D) (hTD : T ⊆ D)
    (hPQ : Disjoint P Q) (hPT : Disjoint P T) (hQT : Disjoint Q T)
    (hP : P.card = 2) (hQ : Q.card = 2) (hT : T.card = 2)
    (hFull : finrank F (labelSpan (F := F) v D) = 7)
    (hPRank : finrank F (labelSpan (F := F) v (D \ P)) = 6)
    (hQRank : finrank F (labelSpan (F := F) v (D \ Q)) = 6)
    (hTRank : finrank F (labelSpan (F := F) v (D \ T)) = 6)
    (hFive : ∀ S ⊆ D, S.card = 5 → 5 ≤ finrank F (labelSpan (F := F) v S)) :
    ∀ i ∈ D, finrank F (labelSpan (F := F) v (D.erase i)) = 7 := by
  intro i hi
  by_cases hiP : i ∈ P
  · exact rank_seven_no_essential_label_with_two_disjoint_pairs v D Q T i hD hi hQD hTD hQT
      (Finset.disjoint_left.mp hPQ hiP) (Finset.disjoint_left.mp hPT hiP) hQ hT hFull hQRank hTRank hFive
  · by_cases hiQ : i ∈ Q
    · exact rank_seven_no_essential_label_with_two_disjoint_pairs v D P T i hD hi hPD hTD hPT
        hiP (Finset.disjoint_left.mp hQT hiQ) hP hT hFull hPRank hTRank hFive
    · exact rank_seven_no_essential_label_with_two_disjoint_pairs v D P Q i hD hi hPD hQD hPQ
        hiP hiQ hP hQ hFull hPRank hQRank hFive

theorem label_erasure_rank_submodular (v : ι → V) (D P Q : Finset ι) :
    finrank F (labelSpan (F := F) v (D \ (P ∪ Q))) +
        finrank F (labelSpan (F := F) v (D \ (P ∩ Q))) ≤
      finrank F (labelSpan (F := F) v (D \ P)) + finrank F (labelSpan (F := F) v (D \ Q)) := by
  classical
  let A := labelSpan (F := F) v (D \ P)
  let B := labelSpan (F := F) v (D \ Q)
  have hUnion : (D \ P) ∪ (D \ Q) = D \ (P ∩ Q) := by
    ext i
    by_cases hD : i ∈ D <;> by_cases hP : i ∈ P <;> by_cases hQ : i ∈ Q <;> simp [hD,hP,hQ]
  have hJoin : A ⊔ B = labelSpan (F := F) v (D \ (P ∩ Q)) := by
    rw [← hUnion,labelSpan,Finset.coe_union,Set.image_union,Submodule.span_union]
    rfl
  have hMeet : labelSpan (F := F) v (D \ (P ∪ Q)) ≤ A ⊓ B := by
    apply le_inf
    · exact labelSpan_mono v (fun i hi => Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hi).1,
        fun h => (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_left _ h)⟩)
    · exact labelSpan_mono v (fun i hi => Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hi).1,
        fun h => (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_right _ h)⟩)
  have hDim := Submodule.finrank_sup_add_finrank_inf_eq A B
  rw [hJoin] at hDim
  have hLe := Submodule.finrank_mono hMeet
  exact (Nat.add_le_add_right hLe _).trans (by rw [Nat.add_comm]; exact hDim.le)

theorem rank_six_cut_pair_cannot_cross_disjoint_pairs
    (v : ι → V) (D P Q : Finset ι) (a b : ι) (hD : D.card = 10)
    (hPD : P ⊆ D) (hQD : Q ⊆ D) (hDis : Disjoint P Q) (ha : a ∈ P) (hb : b ∈ Q)
    (hP : P.card = 2) (hQ : Q.card = 2)
    (hEa : finrank F (labelSpan (F := F) v (D.erase a)) = 7)
    (hEb : finrank F (labelSpan (F := F) v (D.erase b)) = 7)
    (hPRank : finrank F (labelSpan (F := F) v (D \ P)) = 6)
    (hQRank : finrank F (labelSpan (F := F) v (D \ Q)) = 6)
    (hJRank : finrank F (labelSpan (F := F) v (D \ {a,b})) = 6)
    (hFive : ∀ S ⊆ D, S.card = 5 → 5 ≤ finrank F (labelSpan (F := F) v S)) : False := by
  classical
  let J : Finset ι := {a,b}
  have haQ : a ∉ Q := Finset.disjoint_left.mp hDis ha
  have hbP : b ∉ P := fun h => Finset.disjoint_left.mp hDis h hb
  have hab : a ≠ b := fun h => haQ (h.symm ▸ hb)
  have hPJ : P ∩ J = {a} := by
    ext i
    by_cases h : i = a
    · subst i
      simp [J,ha]
    · by_cases he : i = b
      · subst i
        simp [J,hbP,hab.symm]
      · simp [J,h,he]
  have hMid : finrank F (labelSpan (F := F) v (D \ (P ∪ J))) ≤ 5 := by
    have hh := label_erasure_rank_submodular (F := F) v D P J
    change finrank F (labelSpan (F := F) v (D \ J)) = 6 at hJRank
    rw [hPJ,Finset.sdiff_singleton_eq_erase,hEa,hPRank,hJRank] at hh
    omega
  have hPQJ : (P ∪ J) ∩ Q = {b} := by
    ext i
    by_cases he : i = b
    · subst i
      simp [J,hb]
    · by_cases hQ : i ∈ Q
      · have hP : i ∉ P := Finset.disjoint_left.mp hDis.symm hQ
        have hA : i ≠ a := fun he => haQ (he ▸ hQ)
        simp [J,hQ,hP,hA,he]
      · simp [hQ,he]
  have hPQunion : (P ∪ J) ∪ Q = P ∪ Q := by
    have hSub : J ⊆ P ∪ Q := by
      intro i hi
      rcases Finset.mem_insert.mp hi with h | h
      · exact h.symm ▸ Finset.mem_union_left _ ha
      · exact (Finset.mem_singleton.mp h).symm ▸ Finset.mem_union_right _ hb
    rw [Finset.union_right_comm,Finset.union_eq_left.mpr hSub]
  have hh := label_erasure_rank_submodular (F := F) v D (P ∪ J) Q
  rw [hPQJ,hPQunion,Finset.sdiff_singleton_eq_erase,hEb,hQRank] at hh
  have hRem : (D \ (P ∪ Q)).card = 6 := by
    rw [Finset.card_sdiff_of_subset (Finset.union_subset hPD hQD),Finset.card_union_of_disjoint hDis,hD,hP,hQ]
  obtain ⟨S,hSsub,hS⟩ := Finset.exists_subset_card_eq (show 5 ≤ (D \ (P ∪ Q)).card by omega)
  have hLow := hFive S (hSsub.trans Finset.sdiff_subset) hS
  have hLe := Submodule.finrank_mono (labelSpan_mono (F := F) v hSsub)
  omega

end OctonionRank
