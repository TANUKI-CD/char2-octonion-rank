import OctonionRank.BorderRank.FlagCertificate
import OctonionRank.BorderRank.LinePatterns
import OctonionRank.BorderRank.PartitionIncidence

namespace OctonionRank.BorderApolarity
open BorderPartition Module Submodule

abbrev Comparisons := List (Fin 5 × Fin 5)

private def key (b p : ℕ) : Fin 5 := selected b p Fin.succ

private theorem selected_key (b p : ℕ) (c : Fin 625) :
    selected b p (digit c) = Fin.cases (motive := fun _ => Fin 5) 0 (digit c) (key b p) := by
  unfold key selected
  split_ifs <;> rfl

def comparisons (b : ℕ) (P : PairPartition) : Comparisons :=
  (((List.finRange 64).map fun (i : Fin 64) => (key b i, key b (P.rep i))).filter
    (fun p => p.1 != p.2)).eraseDups

structure ColorTest where
  plane : PairPartition
  pairs : Comparisons
  deriving Repr

def ColorTest.check (T : ColorTest) (b : ℕ) := T.pairs == comparisons b T.plane

def ColorTest.accepts (T : ColorTest) (c : Fin 625) := T.pairs.all fun p =>
  Fin.cases (motive := fun _ => Fin 5) 0 (digit c) p.1 == Fin.cases (motive := fun _ => Fin 5) 0 (digit c) p.2

theorem accepts_iff (T : ColorTest) (b : ℕ) (hc : T.check b = true) (c : Fin 625) :
    T.accepts c = true ↔ patternMem b c T.plane = true := by
  have h := beq_iff_eq.mp hc
  unfold ColorTest.accepts patternMem
  rw [h]
  simp only [comparisons, List.all_eq_true, List.mem_eraseDups, List.mem_filter, List.mem_map,
    List.mem_finRange, true_and, bne_iff_ne, beq_iff_eq, selected_key]
  constructor
  · intro hh i _
    by_cases he : key b i = key b (T.plane.rep i)
    · rw [he]
    · exact hh _ ⟨⟨i, rfl⟩, he⟩
  · rintro hh _ ⟨⟨i,rfl⟩,_⟩
    exact hh i trivial

structure SliceTests where
  bound : ℕ
  test : Site → ColorTest

def SliceTests.passes (s : SliceTests) (c : Fin 625) :=
  decide (15 ≤ s.bound + (Finset.univ.filter fun h => (s.test h).accepts c).card)

def lineCheck (low upper : ColorTest) (s : Bool → SliceTests) (final : List ColorTest) :=
  (List.finRange 625).all fun c =>
    !(upper.accepts c) || low.accepts c || !(s false |>.passes c) || !(s true |>.passes c) ||
      final.any (fun t => t.accepts c)

theorem finish_line {K : Type*} [Field K] {E : PairSpace K} (a : Mode) (k : Fin 40)
    (low upper : ColorTest) (s : Bool → SliceTests) (final : List ColorTest)
    (hlo : low.check (blocks a k) = true) (hup : upper.check (blocks a k) = true)
    (hs : ∀ d h, ((s d).test h).check (blocks a k) = true)
    (hfinal : ∀ t ∈ final, t.check (blocks a k) = true ∧ refines low.plane t.plane = true)
    (hc : lineCheck low upper s final = true)
    (hLE : pairPlane K low.plane ≤ E) (hEU : E ≤ pairPlane K upper.plane)
    (hd : finrank K E = finrank K (pairPlane K low.plane) + 1)
    (hp : ∀ d, 15 ≤ finrank K (prolongation E d))
    (hl : ∀ d, finrank K (prolongation (pairPlane K low.plane) d) ≤ (s d).bound)
    (hG : ∀ d h, pairPlane K low.plane ≤ pairPlane K ((s d).test h).plane)
    (hproj : ∀ d, ∀ x ∈ prolongation (pairPlane K upper.plane) d, ∀ h,
      pairSlice h x ∈ pairPlane K ((s d).test h).plane)
    (z : Fin 4 → K) (hx : param (blocks a k) z ∈ E) (hn : param (blocks a k) z ∉ pairPlane K low.plane) :
    ∃ t ∈ final, E ≤ pairPlane K t.plane := by
  obtain ⟨c, hm⟩ := exists_pattern a k z
  have matchTest (t : ColorTest) (ht : t.check (blocks a k) = true) :
      t.accepts c = true ↔ param (blocks a k) z ∈ pairPlane K t.plane :=
    (accepts_iff t _ ht c).trans (hm _).symm
  have hu := (matchTest upper hup).2 (hEU hx)
  have hb : low.accepts c = false := Bool.eq_false_iff.mpr fun he => hn ((matchTest low hlo).1 he)
  have hpass (d : Bool) : (s d).passes c = true := by
    obtain ⟨sites, hsites, hdim⟩ := prolongation_bound_of_slice_spaces d hLE hEU hd _ (hG d) (hproj d)
    have hsub : sites ⊆ Finset.univ.filter (fun h => ((s d).test h).accepts c) := by
      intro h hh
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (matchTest _ (hs d h)).2 (hsites h hh hx)⟩
    exact decide_eq_true ((hp d).trans (hdim.trans (Nat.add_le_add (hl d) (Finset.card_le_card hsub))))
  have he := List.all_eq_true.mp hc c (List.mem_finRange _)
  simp only [hu, Bool.not_true, hb, Bool.false_or, hpass] at he
  obtain ⟨t, ht, hy⟩ := List.any_eq_true.mp he
  exact ⟨t, ht, fill hLE (space_le pairIndex (hfinal t ht).2) hd.le hx
    ((matchTest t (hfinal t ht).1).1 hy) hn⟩

end OctonionRank.BorderApolarity
