import OctonionRank.LowerBound.SingularSixCircuitJetCodim
import OctonionRank.LowerBound.SingularSixCircuitGaleResidue
import Mathlib.Algebra.MvPolynomial.Funext

namespace OctonionRank

open Module MvPolynomial
open scoped Classical

variable {F : Type*} [Field F]

/-- Restriction of a chart polynomial to the line `t ↦ (c₁t,c₂t)`. -/
noncomputable def lineRestrict (c : Fin 2 → F) : MvPolynomial (Fin 2) F →ₐ[F] Polynomial F :=
  aeval (fun i => Polynomial.C (c i) * Polynomial.X)

theorem lineRestrict_coeff (c : Fin 2 → F) (P : MvPolynomial (Fin 2) F) (k : ℕ) :
    (lineRestrict c P).coeff k = MvPolynomial.eval c (homogeneousComponent k P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial m a =>
    have hh := homogeneousComponent_of_mem (m := k) (n := m.degree)
      (show monomial m a ∈ homogeneousSubmodule (Fin 2) F m.degree from isHomogeneous_monomial a rfl)
    rw [hh]
    simp only [lineRestrict,aeval_monomial]
    have hprod : (m.prod fun i e => (Polynomial.C (c i) * Polynomial.X) ^ e) =
        Polynomial.C (m.prod fun i e => c i ^ e) * Polynomial.X ^ m.degree := by
      rw [Finsupp.prod,Finsupp.prod,Finsupp.degree_apply,map_prod Polynomial.C,← Finset.prod_pow_eq_pow_sum,
        ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      rw [mul_pow,Polynomial.C_pow]
    rw [hprod,Polynomial.algebraMap_apply,← mul_assoc,← Polynomial.C_mul,Polynomial.coeff_C_mul_X_pow]
    by_cases hk : m.degree = k
    · subst hk; simp [eval_monomial]
    · simp [Ne.symm hk]
  | add p q hp hq => rw [map_add,Polynomial.coeff_add,hp,hq,map_add,map_add]

theorem homogeneousComponent_eq_zero_of_highOrder {P : MvPolynomial (Fin 2) F} {s : ℕ}
    (hP : HighOrder P s) {k : ℕ} (hk : k < s) : homogeneousComponent k P = 0 := by
  ext m
  rw [coeff_homogeneousComponent]
  split_ifs with h
  · exact hP m (h ▸ hk)
  · simp

theorem lineRestrict_coeff_eq_zero_of_highOrder (c : Fin 2 → F) {P : MvPolynomial (Fin 2) F} {s : ℕ}
    (hP : HighOrder P s) {k : ℕ} (hk : k < s) : (lineRestrict c P).coeff k = 0 := by
  rw [lineRestrict_coeff,homogeneousComponent_eq_zero_of_highOrder hP hk,map_zero]

theorem lineRestrict_trailing_ge (c : Fin 2 → F) {P : MvPolynomial (Fin 2) F} {s : ℕ}
    (hP : HighOrder P s) (hne : lineRestrict c P ≠ 0) : s ≤ (lineRestrict c P).natTrailingDegree := by
  by_contra hlt
  push Not at hlt
  have := Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hne
  exact this (lineRestrict_coeff_eq_zero_of_highOrder c hP hlt)

theorem lineRestrict_trailing_eq (c : Fin 2 → F) {P : MvPolynomial (Fin 2) F} {s : ℕ}
    (hP : HighOrder P s) (hc : MvPolynomial.eval c (homogeneousComponent s P) ≠ 0) :
    lineRestrict c P ≠ 0 ∧ (lineRestrict c P).natTrailingDegree = s := by
  have hcoeff : (lineRestrict c P).coeff s ≠ 0 := by rw [lineRestrict_coeff]; exact hc
  have hne : lineRestrict c P ≠ 0 := fun h => hcoeff (by rw [h,Polynomial.coeff_zero])
  refine ⟨hne,le_antisymm (Polynomial.natTrailingDegree_le_of_ne_zero hcoeff)
    (lineRestrict_trailing_ge c hP hne)⟩

/-- Over an infinite field, finitely many nonzero polynomials have a common non-root. -/
theorem exists_common_nonroot [Infinite F] {ι : Type*} (S : Finset ι) (P : ι → MvPolynomial (Fin 2) F)
    (hP : ∀ i ∈ S, P i ≠ 0) : ∃ c : Fin 2 → F, ∀ i ∈ S, MvPolynomial.eval c (P i) ≠ 0 := by
  have hprod : (∏ i ∈ S, P i) ≠ 0 := Finset.prod_ne_zero_iff.mpr hP
  by_contra hall
  push Not at hall
  apply hprod
  apply MvPolynomial.funext
  intro c
  obtain ⟨i,hi,hz⟩ := hall c
  rw [map_prod,map_zero]
  exact Finset.prod_eq_zero hi hz

end OctonionRank
