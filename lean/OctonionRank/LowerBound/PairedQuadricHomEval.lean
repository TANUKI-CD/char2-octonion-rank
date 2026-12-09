import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.Polynomial.FieldDivision
import OctonionRank.LowerBound.PairedQuadricCharTwo

/-! Homogeneous evaluation of a univariate polynomial of formal degree `n` at a pair, used
for binary forms written in an affine chart. -/

namespace OctonionRank

open Polynomial Finset

variable {F : Type*} [Field F]

/-- Homogeneous evaluation at a pair of polynomials. -/
noncomputable def homEval (n : ℕ) (P a b : F[X]) : F[X] :=
  ∑ k ∈ range (n + 1), C (P.coeff k) * a ^ (n - k) * b ^ k

/-- Homogeneous evaluation at a pair of scalars. -/
def homEvalF (n : ℕ) (P : F[X]) (a b : F) : F :=
  ∑ k ∈ range (n + 1), P.coeff k * a ^ (n - k) * b ^ k

theorem eval_homEval (n : ℕ) (P a b : F[X]) (x : F) :
    (homEval n P a b).eval x = homEvalF n P (a.eval x) (b.eval x) := by
  simp [homEval, homEvalF, eval_finsetSum]

theorem homEvalF_of_ne {n : ℕ} {P : F[X]} (hP : P.natDegree ≤ n) {a : F} (ha : a ≠ 0) (b : F) :
    homEvalF n P a b = a ^ n * P.eval (b / a) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hP), mul_sum]
  unfold homEvalF
  apply sum_congr rfl
  intro k hk
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [div_pow]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk'
  rw [Nat.add_sub_cancel_left, pow_add]
  field_simp

theorem homEvalF_zero_left (n : ℕ) (P : F[X]) (b : F) : homEvalF n P 0 b = P.coeff n * b ^ n := by
  unfold homEvalF
  rw [sum_eq_single n]
  · simp
  · intro k hk hkn
    have : n - k ≠ 0 := by have := mem_range.mp hk; omega
    simp [zero_pow this]
  · intro h; exact absurd (mem_range.mpr (Nat.lt_succ_self n)) h

theorem homEvalF_mul {m n : ℕ} {P Q : F[X]} (hP : P.natDegree ≤ m) (hQ : Q.natDegree ≤ n)
    (a b : F) : homEvalF (m + n) (P * Q) a b = homEvalF m P a b * homEvalF n Q a b := by
  by_cases ha : a = 0
  · subst ha
    rw [homEvalF_zero_left, homEvalF_zero_left, homEvalF_zero_left,
      coeff_mul_add_eq_of_natDegree_le hP hQ]
    ring
  · rw [homEvalF_of_ne (natDegree_mul_le.trans (add_le_add hP hQ)) ha,
      homEvalF_of_ne hP ha, homEvalF_of_ne hQ ha, eval_mul, pow_add]
    ring

theorem homEval_mul [Infinite F] {m n : ℕ} {P Q : F[X]} (hP : P.natDegree ≤ m)
    (hQ : Q.natDegree ≤ n) (a b : F[X]) :
    homEval (m + n) (P * Q) a b = homEval m P a b * homEval n Q a b := by
  apply Polynomial.funext
  intro x
  rw [eval_mul, eval_homEval, eval_homEval, eval_homEval, homEvalF_mul hP hQ]

theorem natDegree_homEval_le {n d : ℕ} (P : F[X]) {a b : F[X]} (ha : a.natDegree ≤ d)
    (hb : b.natDegree ≤ d) : (homEval n P a b).natDegree ≤ n * d := by
  unfold homEval
  apply natDegree_sum_le_of_forall_le
  intro k hk
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  calc natDegree (C (P.coeff k) * a ^ (n - k) * b ^ k)
      ≤ natDegree (C (P.coeff k) * a ^ (n - k)) + natDegree (b ^ k) := natDegree_mul_le
    _ ≤ (natDegree (C (P.coeff k)) + natDegree (a ^ (n - k))) + natDegree (b ^ k) :=
        Nat.add_le_add_right natDegree_mul_le _
    _ ≤ (0 + (n - k) * d) + k * d := by
        gcongr
        · simp
        · exact natDegree_pow_le_of_le _ ha
        · exact natDegree_pow_le_of_le _ hb
    _ = n * d := by rw [zero_add, ← add_mul, Nat.sub_add_cancel hk']

theorem coeff_homEval {n d : ℕ} (P : F[X]) {a b : F[X]} (ha : a.natDegree ≤ d)
    (hb : b.natDegree ≤ d) :
    (homEval n P a b).coeff (n * d) = homEvalF n P (a.coeff d) (b.coeff d) := by
  unfold homEval homEvalF
  rw [finsetSum_coeff]
  apply sum_congr rfl
  intro k hk
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [mul_assoc, coeff_C_mul, mul_assoc]
  congr 1
  have e : n * d = (n - k) * d + k * d := by rw [← add_mul, Nat.sub_add_cancel hk']
  rw [e, coeff_mul_add_eq_of_natDegree_le (natDegree_pow_le_of_le _ ha)
    (natDegree_pow_le_of_le _ hb), coeff_pow_of_natDegree_le ha, coeff_pow_of_natDegree_le hb]

theorem homEval_zero_deg (P a b : F[X]) : homEval 0 P a b = C (P.coeff 0) := by
  simp [homEval]

/-- Coprime polynomials with a nonzero top coefficient have no common zero, also at
infinity. -/
theorem homEvalF_common_zero {n : ℕ} {P Q : F[X]} (hcop : IsCoprime P Q) (hP : P.natDegree ≤ n)
    (hQ : Q.natDegree ≤ n) (htop : P.coeff n ≠ 0 ∨ Q.coeff n ≠ 0) {a b : F}
    (hab : a ≠ 0 ∨ b ≠ 0) (h1 : homEvalF n P a b = 0) (h2 : homEvalF n Q a b = 0) : False := by
  by_cases ha : a = 0
  · subst ha
    have hb : b ≠ 0 := hab.resolve_left (fun h => h rfl)
    rw [homEvalF_zero_left] at h1 h2
    have hbn : b ^ n ≠ 0 := pow_ne_zero _ hb
    rcases htop with h | h
    · exact h ((mul_eq_zero.mp h1).resolve_right hbn)
    · exact h ((mul_eq_zero.mp h2).resolve_right hbn)
  · rw [homEvalF_of_ne hP ha] at h1
    rw [homEvalF_of_ne hQ ha] at h2
    have han : a ^ n ≠ 0 := pow_ne_zero _ ha
    have e1 := (mul_eq_zero.mp h1).resolve_left han
    have e2 := (mul_eq_zero.mp h2).resolve_left han
    obtain ⟨u, v, huv⟩ := hcop
    have := congrArg (eval (b / a)) huv
    simp [eval_add, eval_mul, e1, e2] at this

end OctonionRank
