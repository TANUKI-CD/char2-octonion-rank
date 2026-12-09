import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Powerset

namespace OctonionRank

open scoped BigOperators

/-- Minimum combined lower bound for two base orders summing to at least
the number of pole lines through the point minus one. -/
def poleBaseLengthCharge (m : ℕ) : ℕ := m * m / 4

theorem pole_charge_minimum_from_two_orders (m a b : ℕ)
    (hm : 2 ≤ m ∧ m ≤ 6) (hab : m - 1 ≤ a+b) :
    poleBaseLengthCharge m ≤ Nat.choose (a+1) 2 + Nat.choose (b+1) 2 := by
  obtain ⟨hmL,hmU⟩ := hm
  by_cases ha : a ≤ 4
  · by_cases hb : b ≤ 4
    · interval_cases m <;> interval_cases a <;> interval_cases b <;>
        norm_num [poleBaseLengthCharge,Nat.choose] at *
    · have h : Nat.choose 6 2 ≤ Nat.choose (b+1) 2 := Nat.choose_le_choose 2 (by omega)
      have hq : poleBaseLengthCharge m ≤ 9 := by interval_cases m <;> decide
      have hh : Nat.choose 6 2 = 15 := by decide
      omega
  · have h : Nat.choose 6 2 ≤ Nat.choose (a+1) 2 := Nat.choose_le_choose 2 (by omega)
    have hq : poleBaseLengthCharge m ≤ 9 := by interval_cases m <;> decide
    have hh : Nat.choose 6 2 = 15 := by decide
    omega

theorem pole_charge_two_thirds_pair_count_except_multiplicity_five (m : ℕ) (hm : m ≤ 5) :
    2 * Nat.choose m 2 ≤ 3 * poleBaseLengthCharge m + if m = 5 then 2 else 0 := by
  interval_cases m <;> decide

theorem pole_base_length_lower_of_pair_count {ι : Type*}
    (S : Finset ι) (m : ι → ℕ) (n : ℕ) (h : ∀ i ∈ S, m i ≤ 5)
    (hPairs : (∑ i ∈ S, Nat.choose (m i) 2) = Nat.choose n 2) :
    2 * Nat.choose n 2 ≤ 3 * (∑ i ∈ S, poleBaseLengthCharge (m i)) +
      2 * (S.filter (fun i => m i = 5)).card := by
  have hSum := Finset.sum_le_sum (s := S)
    (fun i hi => pole_charge_two_thirds_pair_count_except_multiplicity_five (m i) (h i hi))
  have hFive : (∑ i ∈ S, if m i = 5 then 2 else 0) = 2 * (S.filter (fun i => m i = 5)).card := by
    rw [← Finset.sum_filter]
    simp [Nat.mul_comm]
  rwa [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,hPairs,hFive] at hSum

theorem pole_line_pairs_counted_at_their_intersection {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (S : Finset ι) (L : Finset α) (T : ι → Finset α)
    (hSub : ∀ i ∈ S, T i ⊆ L)
    (hUnique : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (T i ∩ T j).card ≤ 1)
    (hMeet : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → ∃ i ∈ S, a ∈ T i ∧ b ∈ T i) :
    (∑ i ∈ S, Nat.choose (T i).card 2) = Nat.choose L.card 2 := by
  let pairs (i : ι) := (T i).powersetCard 2
  have hUnion : S.biUnion pairs = L.powersetCard 2 := by
    ext B
    constructor
    · intro h
      obtain ⟨i,hi,hB⟩ := Finset.mem_biUnion.mp h
      obtain ⟨hBSub,hBC⟩ := Finset.mem_powersetCard.mp hB
      exact Finset.mem_powersetCard.mpr ⟨hBSub.trans (hSub i hi),hBC⟩
    · intro h
      obtain ⟨hBL,hB⟩ := Finset.mem_powersetCard.mp h
      obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp hB
      obtain ⟨i,hi,ha,hb⟩ := hMeet a (hBL (by simp)) b (hBL (by simp)) hab
      exact Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_powersetCard.mpr ⟨Finset.insert_subset ha
        (Finset.singleton_subset_iff.mpr hb),hB⟩⟩
  have hDis : (S : Set ι).PairwiseDisjoint pairs := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro B hBi hBj
    obtain ⟨hBSub,hBC⟩ := Finset.mem_powersetCard.mp hBi
    have hle := Finset.card_le_card
      (show B ⊆ T i ∩ T j from fun b hb => Finset.mem_inter.mpr ⟨hBSub hb,(Finset.mem_powersetCard.mp hBj).1 hb⟩)
    have h := hUnique i hi j hj hij
    omega
  have h := Finset.card_biUnion hDis
  rw [hUnion,Finset.card_powersetCard] at h
  simpa only [pairs,Finset.card_powersetCard] using h.symm

theorem pole_charge_pays_for_pairs_across_a_concurrence (m : ℕ) (hm : m ≤ 6) :
    m-1 ≤ poleBaseLengthCharge m := by
  interval_cases m <;> decide

theorem pole_base_length_lower_with_sixfold {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (q : ι) (hq : q ∈ S) (m : ι → ℕ) (n : ℕ) (hmq : m q = 6)
    (h : ∀ i ∈ S, m i ≤ 6)
    (hCross : 6 * (n-6) ≤ ∑ i ∈ S.erase q, (m i - 1)) :
    9 + 6 * (n-6) ≤ ∑ i ∈ S, poleBaseLengthCharge (m i) := by
  have hBound := Finset.sum_le_sum (s := S.erase q)
    (fun i hi => pole_charge_pays_for_pairs_across_a_concurrence (m i) (h i (Finset.mem_erase.mp hi).2))
  have hSplit := Finset.sum_erase_add S (fun i => poleBaseLengthCharge (m i)) hq
  rw [hmq] at hSplit
  change (∑ i ∈ S.erase q, poleBaseLengthCharge (m i)) + 9 = _ at hSplit
  omega

theorem pole_arrangement_at_most_two_fivefold_points {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (S : Finset ι) (L : Finset α) (T : ι → Finset α) (hL : L.card ≤ 11)
    (hSub : ∀ i ∈ S, T i ⊆ L)
    (hIntersection : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (T i ∩ T j).card ≤ 1) :
    (S.filter (fun i => (T i).card = 5)).card ≤ 2 := by
  by_contra! h
  obtain ⟨R,hR,hCard⟩ := Finset.exists_subset_card_eq (show 3 ≤ (S.filter (fun i => (T i).card = 5)).card by omega)
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := Finset.card_eq_three.mp hCard
  have ha := Finset.mem_filter.mp (hR (show a ∈ ({a,b,c} : Finset ι) by simp))
  have hb := Finset.mem_filter.mp (hR (show b ∈ ({a,b,c} : Finset ι) by simp))
  have hc := Finset.mem_filter.mp (hR (show c ∈ ({a,b,c} : Finset ι) by simp))
  have hAB := Finset.card_union_add_card_inter (T a) (T b)
  have hABC := Finset.card_union_add_card_inter (T a ∪ T b) (T c)
  rw [ha.2,hb.2] at hAB
  rw [hc.2] at hABC
  have hAB' := hIntersection a ha.1 b hb.1 hab
  have hAC := hIntersection a ha.1 c hc.1 hac
  have hBC := hIntersection b hb.1 c hc.1 hbc
  have hCross : ((T a ∪ T b) ∩ T c).card ≤ 2 := by
    rw [Finset.union_inter_distrib_right]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add hAC hBC)
  have hFull := Finset.card_le_card (Finset.union_subset (Finset.union_subset (hSub a ha.1) (hSub b hb.1)) (hSub c hc.1))
  omega

theorem mixed_singular_pole_count_without_triples_exceeds_length
    (n length five : ℕ) (hn : n = 10 ∨ n = 11 ∨ n = 12)
    (hLength : length ≤ if n = 10 then 27 else if n = 11 then 33 else 38)
    (hFive : five ≤ if n = 12 then 0 else 2)
    (hLower : 2 * Nat.choose n 2 ≤ 3 * length + 2 * five) :
    False := by
  rcases hn with rfl | rfl | rfl <;> norm_num [Nat.choose] at hLength hFive hLower <;> omega

end OctonionRank
