import OctonionRank.LowerBound.OneShortConic
import OctonionRank.LowerBound.ConicRootTriads

namespace OctonionRank

open Module

variable {F : Type*} [Field F] [CharP F 2] [IsAlgClosed F]

theorem zorn_one_short_without_quartic_gives_four_triads
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (p q z : Vec 8 F) (hp : zornNorm p = 0) (hq : zornNorm q = 0)
    (hpq : zornPolar p q = 1) (hpz : zornPolar p z = 0) (hqz : zornPolar q z = 0)
    (hz : zornNorm z = 1)
    (E : Finset (Fin 18)) (hE : E.card = 6)
    (hEzero : ∀ i ∈ E, dot (d.a i) p = 0 ∧ dot (d.a i) q = 0 ∧ dot (d.a i) z = 0)
    (hP : (activeLabels d p).card = 4)
    (hNoA : ∀ x : Vec 8 F, x ≠ 0 → zornNorm x = 0 →
      (activeLabels d x).card ≠ 5 ∧ (activeLabels d x).card ≠ 6 ∧ (activeLabels d x).card ≠ 7)
    (hNoShort : ∀ t : F, (activeLabels d (zornConicParameter p q z (some t))).card ≠ 4)
    (hNoQuartic : ∀ t : F, (conicZeroLabels d E p q z (some t)).card ≠ 4) :
    let L := Finset.univ \ E
    let G := conicInputGaleRow d L
    let H := conicOutputGaleRow d L
    ∃ D : Fin 4 → Finset L,
      (∀ i j, i ≠ j → Disjoint (D i) (D j)) ∧
      Finset.univ.biUnion D = Finset.univ ∧
      ∀ i, (D i).card = 3 ∧ finrank F (labelSpan (F := F) G (D i)) = 1 ∧
        finrank F (labelSpan (F := F) H (D i)) = 1 := by
  classical
  dsimp only
  let L := Finset.univ \ E
  let P := activeLabels d p
  let G := conicInputGaleRow d L
  let H := conicOutputGaleRow d L
  let Z := conicZeroLabels d E p q z
  have hL : Fintype.card L = 12 := by
    rw [Fintype.card_coe,Finset.card_sdiff_of_subset (Finset.subset_univ E),
      Finset.card_univ,Fintype.card_fin,hE]
  have hz0 : zornNorm z ≠ 0 := by simp [hz]
  have hEz (i : Fin 18) (hi : i ∈ E) : dot (d.a i) z = 0 := (hEzero i hi).2.2
  have hNo0 := zorn_conic_actual_gale_rows_nonzero d p q z hp hq hpq hpz hqz hz E hEzero
  have hFour (A : Finset L) (hA : A.card = 4) :=
    (zorn_conic_four_gale_rows_rank_at_least_two d E hE z hz0 hEz A hA).1
  have hTwo (t : F) (ht : (Z (some t)).Nonempty) :
      (Z (some t)).card = 2 ∧
      ((P.filter fun i => dot (d.a i) (zornConicParameter p q z (some t)) = 0).card = 1) := by
    have h := zorn_one_short_finite_root_color_counts d p q z hp hq hpq hpz hqz hz E hE hEzero hP t
    have hCounts : (Z (some t)).card =
        2 * (P.filter fun i => dot (d.a i) (zornConicParameter p q z (some t)) = 0).card := h.2
    have hDeg := zorn_conic_root_degrees d p q z hp hq hpq hpz hqz hz
      E hE hEzero hNoA (some t) ht
    change (Z (some t)).card = 2 ∨ (Z (some t)).card = 3 ∨ (Z (some t)).card = 4 ∨ (Z (some t)).card = 8 at hDeg
    have hNo4 := hNoQuartic t
    change (Z (some t)).card ≠ 4 at hNo4
    have hNo8 : (Z (some t)).card ≠ 8 := by
      intro h
      apply hNoShort t
      rw [conic_active_count_eq _ E p q z hEzero,hE]
      change 18 - 6 - (Z (some t)).card = 4
      rw [h]
    exact ⟨by omega,by omega⟩
  have hPair (t : F) (ht : (Z (some t)).Nonempty) :
      finrank F (labelSpan (F := F) G (Z (some t))) = 1 ∧
      finrank F (labelSpan (F := F) H (Z (some t))) = 1 := by
    have hG := labelSpan_positive_of_nonzero (F := F) G (fun i => (hNo0 i).1) _ ht
    have hH := labelSpan_positive_of_nonzero (F := F) H (fun i => (hNo0 i).2) _ ht
    have hR := zorn_conic_gale_row_rank_sum d p q z hp hq hpq hpz hqz hz E hE hEzero (some t)
    change finrank F (labelSpan (F := F) G (Z (some t))) +
      finrank F (labelSpan (F := F) H (Z (some t))) = (Z (some t)).card at hR
    have hCard := (hTwo t ht).1
    exact ⟨by omega,by omega⟩
  have hRoot (i : L) : ∃ R : Finset (Option F), R.card = 2 ∧ ∀ t, t ∈ R ↔ i ∈ Z t := by
    have hz0 := zorn_conic_local_label_nonzero_on_radical d p q z hp hq hpq hpz hqz hz E hE
      hEzero i.1 (Finset.mem_sdiff.mp i.2).2
    obtain ⟨R,hR,hmem⟩ :=
      conic_linear_form_has_two_roots (dot (d.a i.1) p) (dot (d.a i.1) q) (dot (d.a i.1) z) hz0
    refine ⟨R,hR,fun t => ?_⟩
    rw [hmem,mem_conicZeroLabels]
    cases t with
    | none => rfl
    | some s => rw [dot_conic_parameter_some]
  have hFinite (i : L) : ∃ t : F, i ∈ Z (some t) := by
    obtain ⟨S,hS,hMem⟩ := hRoot i
    obtain ⟨s,t,hst,hEq⟩ := Finset.card_eq_two.mp hS
    cases s with
    | some s => exact ⟨s,(hMem _).mp (by rw [hEq]; simp)⟩
    | none =>
      cases t with
      | none => exact (hst rfl).elim
      | some t => exact ⟨t,(hMem _).mp (by rw [hEq]; simp)⟩
  have hStars (i : L) :
      ∃ A B : Finset L, ∃ k ∈ A ∩ B, i ∈ A ∪ B ∧ (A ∪ B).card = 3 ∧
        finrank F (labelSpan (F := F) G A) = 1 ∧ finrank F (labelSpan (F := F) G B) = 1 ∧
        finrank F (labelSpan (F := F) H A) = 1 ∧ finrank F (labelSpan (F := F) H B) = 1 := by
    obtain ⟨t,ht⟩ := hFinite i
    have ht' : (Z (some t)).Nonempty := ⟨i,ht⟩
    obtain ⟨l,hl⟩ := Finset.card_pos.mp (show 0 <
      (P.filter fun i => dot (d.a i) (zornConicParameter p q z (some t)) = 0).card by rw [(hTwo t ht').2]; decide)
    obtain ⟨hlP,hlZ⟩ := Finset.mem_filter.mp hl
    have hlL : l ∈ L := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun he =>
      (mem_activeLabels d p _).mp hlP (hEzero _ he).1⟩
    let k : L := ⟨l,hlL⟩
    have hk : k ∈ Z (some t) := (mem_conicZeroLabels _ _ _ _ _ _ _).mpr hlZ
    obtain ⟨S,hS,hMem⟩ := hRoot k
    have htS := (hMem (some t)).mpr hk
    have hOther : (S.erase (some t)).Nonempty := by
      apply Finset.card_pos.mp
      rw [Finset.card_erase_of_mem htS,hS]
      decide
    obtain ⟨w,hw⟩ := hOther
    obtain ⟨hwne,hwS⟩ := Finset.mem_erase.mp hw
    have hwZ := (hMem w).mp hwS
    cases w with
    | none =>
      exact False.elim ((mem_activeLabels d p _).mp hlP ((mem_conicZeroLabels _ _ _ _ _ _ _).mp hwZ))
    | some s =>
      have hs' : (Z (some s)).Nonempty := ⟨k,hwZ⟩
      let A := Z (some t)
      let B := Z (some s)
      have hDis : A ≠ B := zorn_conic_nonempty_zero_sets_unique d p q z hp hq hpq hpz hqz hz
        E hE hEzero (some t) (some s) hwne.symm ht'
      have hCardA : A.card = 2 := (hTwo t ht').1
      have hCardB : B.card = 2 := (hTwo s hs').1
      have hk' : k ∈ A ∩ B := Finset.mem_inter.mpr ⟨hk,hwZ⟩
      have hCard : (A ∪ B).card = 3 := by
        have hPos := Finset.card_pos.mpr (show (A ∩ B).Nonempty from ⟨k,hk'⟩)
        have hLe := Finset.card_le_card (Finset.inter_subset_left : A ∩ B ⊆ A)
        have hNe : (A ∩ B).card ≠ 2 := by
          intro h
          have hA := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left : A ∩ B ⊆ A) (by omega)
          have hB := Finset.eq_of_subset_of_card_le (Finset.inter_subset_right : A ∩ B ⊆ B) (by omega)
          exact hDis (hA.symm.trans hB)
        have h := Finset.card_union_add_card_inter A B
        omega
      exact ⟨A,B,k,hk',Finset.mem_union_left _ ht,hCard,(hPair t ht').1,(hPair s hs').1,
        (hPair t ht').2,(hPair s hs').2⟩
  obtain ⟨C,hSelf,hCard,hRanks,hClass⟩ := gale_triads_from_overlapping_pairs (F := F) G H
    (fun i => (hNo0 i).1) (fun i => (hNo0 i).2) hFour hStars
  exact triad_classes_give_four_groups (F := F) hL G H C hSelf hCard hRanks hClass

end OctonionRank
