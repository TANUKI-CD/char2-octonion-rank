import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.MvPolynomial.Homogeneous

namespace OctonionRank

open MvPolynomial
open scoped Classical

variable {K σ : Type*} [Field K]

noncomputable local instance : GradedAlgebra (homogeneousSubmodule σ K) := MvPolynomial.gradedAlgebra

theorem homogeneous_component_mul_antidiagonal (p q : MvPolynomial σ K) (n : ℕ) :
    homogeneousComponent n (p*q) =
      ∑ ij ∈ Finset.antidiagonal n, homogeneousComponent ij.1 p * homogeneousComponent ij.2 q := by
  let A := homogeneousSubmodule σ K
  have key (x : MvPolynomial σ K) (i : ℕ) :
      ((DirectSum.decompose A x i : A i) : MvPolynomial σ K) = homogeneousComponent i x :=
    decomposition.decompose'_apply x i
  rw [← key (p*q) n,DirectSum.decompose_mul,DirectSum.coe_mul_apply_eq_sum_antidiagonal]
  simp only [key]

theorem homogeneous_initial_component_mul {p q : MvPolynomial σ K} {a b : ℕ}
    (hp : ∀ i < a, homogeneousComponent i p = 0)
    (hq : ∀ j < b, homogeneousComponent j q = 0) :
    homogeneousComponent (a+b) (p*q) = homogeneousComponent a p * homogeneousComponent b q := by
  rw [homogeneous_component_mul_antidiagonal]
  apply Finset.sum_eq_single (a,b)
  · intro ij hij hne
    have hEq : ij.1 + ij.2 = a+b := Finset.mem_antidiagonal.mp hij
    rcases lt_or_ge ij.1 a with hi | hi
    · rw [hp _ hi,zero_mul]
    · have hj : ij.2 < b := by
        by_contra h
        push_neg at h
        exact hne (Prod.ext (by omega) (by omega))
      rw [hq _ hj,mul_zero]
  · exact fun hn => (hn (Finset.mem_antidiagonal.mpr rfl)).elim

private theorem exists_nonzero_homogeneous_component (p : MvPolynomial σ K) (hp : p ≠ 0) :
    ∃ n, homogeneousComponent n p ≠ 0 := by
  by_contra! h
  apply hp
  rw [← sum_homogeneousComponent p]
  exact Finset.sum_eq_zero fun n _ => h n

private theorem homogeneous_of_minimum_eq_totalDegree
    (p : MvPolynomial σ K) (n : ℕ) (hDegree : p.totalDegree = n)
    (hLower : ∀ i < n, homogeneousComponent i p = 0) :
    p.IsHomogeneous n := by
  have he : p = homogeneousComponent n p := by
    conv_lhs => rw [← sum_homogeneousComponent p]
    apply Finset.sum_eq_single n
    · intro i hi hne
      have hlt := Finset.mem_range.mp hi
      exact hLower i (by omega)
    · exact fun hn => (hn (Finset.mem_range.mpr (by omega))).elim
  rw [he]
  exact homogeneousComponent_isHomogeneous n p

theorem homogeneous_mul_factors {p q : MvPolynomial σ K} {n : ℕ}
    (hp : p ≠ 0) (hq : q ≠ 0) (hHom : (p*q).IsHomogeneous n) :
    p.IsHomogeneous p.totalDegree ∧ q.IsHomogeneous q.totalDegree ∧ p.totalDegree+q.totalDegree = n := by
  let a := Nat.find (exists_nonzero_homogeneous_component p hp)
  let b := Nat.find (exists_nonzero_homogeneous_component q hq)
  have ha : homogeneousComponent a p ≠ 0 := Nat.find_spec (exists_nonzero_homogeneous_component p hp)
  have hb : homogeneousComponent b q ≠ 0 := Nat.find_spec (exists_nonzero_homogeneous_component q hq)
  have ha0 (i : ℕ) (hi : i < a) : homogeneousComponent i p = 0 := by
    by_contra hn
    exact (not_le_of_gt hi) (Nat.find_min' _ hn)
  have hb0 (j : ℕ) (hj : j < b) : homogeneousComponent j q = 0 := by
    by_contra hn
    exact (not_le_of_gt hj) (Nat.find_min' _ hn)
  have hpq : homogeneousComponent (a+b) (p*q) ≠ 0 := by
    rw [homogeneous_initial_component_mul ha0 hb0]
    exact mul_ne_zero ha hb
  have hSum : a+b = n := by
    by_contra hn
    rw [homogeneousComponent_of_mem hHom,ite_eq_right_iff.mpr (fun h => absurd h hn)] at hpq
    exact hpq rfl
  have hA : a ≤ p.totalDegree := le_of_not_gt fun h => ha (homogeneousComponent_eq_zero _ _ h)
  have hB : b ≤ q.totalDegree := le_of_not_gt fun h => hb (homogeneousComponent_eq_zero _ _ h)
  have hDegree := (totalDegree_mul_of_isDomain hp hq).symm.trans (hHom.totalDegree (mul_ne_zero hp hq))
  refine ⟨?_,?_,hDegree⟩
  · exact (show a = p.totalDegree by omega) ▸
      homogeneous_of_minimum_eq_totalDegree p a (by omega) ha0
  · exact (show b = q.totalDegree by omega) ▸
      homogeneous_of_minimum_eq_totalDegree q b (by omega) hb0

end OctonionRank
