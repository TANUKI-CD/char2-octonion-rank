import OctonionRank.LowerBound.GaleResidues
import OctonionRank.LowerBound.SmallRootGraph

namespace OctonionRank

open Module
open scoped BigOperators

variable {F : Type*} [Field F] [CharP F 2] [IsAlgClosed F]

theorem zorn_small_conic_roots_give_four_triads
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (p q z : Vec 8 F) (hp : zornNorm p = 0) (hq : zornNorm q = 0)
    (hpq : zornPolar p q = 1) (hpz : zornPolar p z = 0) (hqz : zornPolar q z = 0)
    (hz : zornNorm z = 1)
    (E : Finset (Fin 18)) (hE : E.card = 6)
    (hEzero : ∀ i ∈ E, dot (d.a i) p = 0 ∧ dot (d.a i) q = 0 ∧ dot (d.a i) z = 0)
    (hSmall : ∀ t : Option F, (conicZeroLabels d E p q z t).card ≤ 3) :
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
  let G := conicInputGaleRow d L
  let H := conicOutputGaleRow d L
  have hL : Fintype.card L = 12 := by
    rw [Fintype.card_coe,Finset.card_sdiff_of_subset (Finset.subset_univ E),
      Finset.card_univ,Fintype.card_fin,hE]
  have hz0 : zornNorm z ≠ 0 := by simp [hz]
  have hEz (i : Fin 18) (hi : i ∈ E) : dot (d.a i) z = 0 := (hEzero i hi).2.2
  obtain ⟨R,hEach,hActual⟩ := zorn_conic_local_roots_finite d p q z hp hq hpq hpz hqz hz E hE hEzero
  let I (x : R) := conicZeroLabels d E p q z x.1
  have hNonempty (x : R) : (I x).Nonempty := (hActual x.1).mp x.2
  have hDegrees (x : R) : (I x).card = 2 ∨ (I x).card = 3 := by
    have h1 := zorn_conic_root_ne_one d p q z hp hq hpq hpz hqz hz E hE hEzero x.1
    have h0 := Finset.card_pos.mpr (hNonempty x)
    have h := hSmall x.1
    change (I x).card ≠ 1 at h1
    change (I x).card ≤ 3 at h
    omega
  have hDistinct (x y : R) (h : x ≠ y) : I x ≠ I y :=
    zorn_conic_nonempty_zero_sets_unique d p q z hp hq hpq hpz hqz hz E hE hEzero
      x.1 y.1 (fun he => h (Subtype.ext he)) (hNonempty x)
  have hNo0 := zorn_conic_actual_gale_rows_nonzero d p q z hp hq hpq hpz hqz hz E hEzero
  have hFull := zorn_conic_full_gale_row_ranks d E hE z hz0 hEz
  have hFour (A : Finset L) (hA : A.card = 4) :=
    zorn_conic_four_gale_rows_rank_at_least_two d E hE z hz0 hEz A hA
  have hPosG (x : R) : 1 ≤ finrank F (labelSpan (F := F) G (I x)) :=
    labelSpan_positive_of_nonzero (F := F) G (fun i => (hNo0 i).1) (I x) (hNonempty x)
  have hPosH (x : R) : 1 ≤ finrank F (labelSpan (F := F) H (I x)) :=
    labelSpan_positive_of_nonzero (F := F) H (fun i => (hNo0 i).2) (I x) (hNonempty x)
  have hRank (x : R) : finrank F (labelSpan (F := F) G (I x)) +
      finrank F (labelSpan (F := F) H (I x)) = (I x).card :=
    zorn_conic_gale_row_rank_sum d p q z hp hq hpq hpz hqz hz E hE hEzero x.1
  have hPair (x : R) (hx : (I x).card = 2) :
      finrank F (labelSpan (F := F) G (I x)) = 1 ∧
      finrank F (labelSpan (F := F) H (I x)) = 1 := by
    have h₁ := hPosG x
    have h₂ := hPosH x
    have h₃ := hRank x
    exact ⟨by omega,by omega⟩
  have hCubic (x : R) (hx : (I x).card = 3) :
      (finrank F (labelSpan (F := F) G (I x)) = 1 ∧
        ∀ i ∈ I x, ∀ j ∈ I x, i ≠ j → 2 ≤ finrank F (labelSpan (F := F) H {i,j})) ∨
      (finrank F (labelSpan (F := F) H (I x)) = 1 ∧
        ∀ i ∈ I x, ∀ j ∈ I x, i ≠ j → 2 ≤ finrank F (labelSpan (F := F) G {i,j})) := by
    rcases zorn_conic_cubic_rank_two_side_pairs d p q z hp hq hpq hpz hqz hz E hE hEzero
      x.1 hx with ⟨h,hP⟩ | ⟨h,hP⟩
    · exact Or.inl ⟨h,fun i hi j hj hij => hP ⟨i,hi⟩ ⟨j,hj⟩ (fun he => hij (congrArg Subtype.val he))⟩
    · exact Or.inr ⟨h,fun i hi j hj hij => hP ⟨i,hi⟩ ⟨j,hj⟩ (fun he => hij (congrArg Subtype.val he))⟩
  have hAdj := small_gale_stars_compatible (F := F) I G H (fun i => (hNo0 i).1)
    (fun i => (hNo0 i).2) (fun A hA => (hFour A hA).1) (fun A hA => (hFour A hA).2)
    hDistinct hPair hCubic hDegrees
  have hSimple (x y : R) (hxy : x ≠ y) : (I x ∩ I y).card ≤ 1 := by
    by_cases hn : (I x ∩ I y).Nonempty
    · exact (hAdj x y hxy hn).1.le
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.card_empty]
      omega
  let mark (x : R) := decide (finrank F (labelSpan (F := F) G (I x)) = 1)
  have hTrue (x : R) : mark x = true ↔ finrank F (labelSpan (F := F) G (I x)) = 1 :=
    by simp [mark]
  have hFalse (x : R) : mark x = false ↔ finrank F (labelSpan (F := F) G (I x)) ≠ 1 :=
    by simp [mark]
  have hCompat (x y : R) (ha : rootAdjacent I x y) :
      (I x).card = (I y).card ∧ ((I x).card = 3 → mark x ≠ mark y) := by
    obtain ⟨_,he,hSide⟩ := hAdj x y ha.1 ha.2
    refine ⟨he,fun hx h => ?_⟩
    have hy : (I y).card = 3 := he.symm.trans hx
    have hRankY := hRank y
    have hG := hPosG y
    have hH := hPosH y
    cases hm : mark x
    · have hF₁ := (hFalse x).mp hm
      have hF₂ := (hFalse y).mp (h.symm.trans hm)
      have hN : finrank F (labelSpan (F := F) H (I y)) = 1 := by omega
      exact hF₁ ((hSide hx).mpr hN)
    · have hF₁ := (hTrue x).mp hm
      have hF₂ := (hTrue y).mp (h.symm.trans hm)
      have hN := (hSide hx).mp hF₁
      omega
  have hD := small_root_gale_rank_four_excludes_cubic (F := F) I hL hEach hSimple mark hDegrees hCompat
    G (fun i => (hNo0 i).1) hFull.1 (fun x hx => (hPair x hx).1) (fun x _ h => (hTrue x).mp h)
    (fun x hx _ => by
      have h₁ := hPosH x
      have h₂ := hRank x
      omega)
  obtain ⟨C,hSelf,hCard,hRanks,hClass⟩ := gale_lines_of_double_roots_are_triads (F := F) I hEach hSimple hD G H
    (fun i => (hNo0 i).1) (fun i => (hNo0 i).2) (fun A hA => (hFour A hA).1) (fun x => hPair x (hD x))
  exact triad_classes_give_four_groups (F := F) hL G H C hSelf hCard hRanks hClass

end OctonionRank
