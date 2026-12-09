import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Lean.Elab.Tactic.Omega

namespace OctonionRank

open scoped BigOperators

variable {R L : Type*} [Fintype R] [DecidableEq R] [Fintype L] [DecidableEq L]

theorem root_weighted_degree_eq
    (I : R → Finset L)
    (hRoot : ∀ i : L, (Finset.univ.filter fun v => i ∈ I v).card = 2)
    (v : R) :
    (I v).card = ∑ w : R, (if v = w then 0 else (I v ∩ I w).card) := by
  classical
  let J (i : L) := Finset.univ.filter fun w => i ∈ I w
  have hdd : (I v).card = ∑ i : L, (if i ∈ I v then 1 else 0) := by
    rw [← Finset.sum_filter]
    simp
  have hTerm (w : R) : (if v = w then 0 else (I v ∩ I w).card) = ∑ i : L,
      (if w ≠ v ∧ i ∈ I v ∧ i ∈ I w then 1 else 0) := by
    by_cases h : v = w
    · simp [h]
    · rw [← Finset.sum_filter]
      simp [h,Ne.symm h,Finset.filter_and]
  simp_rw [hTerm]
  rw [Finset.sum_comm,hdd]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ I v
  · have he : (Finset.univ.filter fun w => w ≠ v ∧ i ∈ I w) = (J i).erase v := by
      ext w
      simp [J]
    rw [← Finset.sum_filter]
    simp only [hi,true_and,ite_true,Finset.sum_const]
    rw [he,Finset.card_erase_of_mem (by simp [J,hi]),hRoot i]
    decide
  · simp [hi]

omit [DecidableEq R] in
theorem root_incidence_total
    (I : R → Finset L)
    (hRoot : ∀ i : L, (Finset.univ.filter fun v => i ∈ I v).card = 2) :
    ∑ v, (I v).card = 2 * Fintype.card L := by
  classical
  have hd (v : R) : (I v).card = ∑ i : L, (if i ∈ I v then 1 else 0) := by
    rw [← Finset.sum_filter]
    simp
  simp_rw [hd]
  rw [Finset.sum_comm]
  have hTerms (i : L) : (∑ v : R, if i ∈ I v then 1 else 0) = 2 := by
    rw [← Finset.sum_filter]
    simpa using hRoot i
  simp [hTerms,mul_comm]

theorem simple_root_neighbor_card
    (I : R → Finset L)
    (hRoot : ∀ i : L, (Finset.univ.filter fun v => i ∈ I v).card = 2)
    (hSimple : ∀ v w, v ≠ w → (I v ∩ I w).card ≤ 1)
    (v : R) :
    (Finset.univ.filter fun w => v ≠ w ∧ (I v ∩ I w).Nonempty).card = (I v).card := by
  rw [root_weighted_degree_eq I hRoot v]
  have he (w : R) : (if v = w then 0 else (I v ∩ I w).card) =
      (if v ≠ w ∧ (I v ∩ I w).Nonempty then 1 else 0) := by
    by_cases hvw : v = w
    · simp [hvw]
    · by_cases hN : (I v ∩ I w).Nonempty
      · have hp := Finset.card_pos.mpr hN
        have hl := hSimple v w hvw
        have h := show (I v ∩ I w).card = 1 by omega
        simp [hvw,hN,h]
      · simp [hvw,Finset.not_nonempty_iff_eq_empty.mp hN]
  simp_rw [he]
  rw [← Finset.sum_filter,Finset.sum_const,Nat.nsmul_eq_mul,mul_one]

end OctonionRank
