import OctonionRank.LowerBound.HomogeneousPolynomialDimensions
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Dimension.RankNullity

namespace OctonionRank

open Module MvPolynomial
open scoped Classical

variable {F σ : Type*} [Field F] [DecidableEq σ]

omit [DecidableEq σ] in
theorem homogeneous_component_mul_fixed_homogeneous {p q : MvPolynomial σ F} {k n : ℕ}
    (hp : p.IsHomogeneous k) :
    homogeneousComponent (k+n) (p*q) = p * homogeneousComponent n q := by
  classical
  let S := Finset.range (q.totalDegree+1)
  have h (i : ℕ) : homogeneousComponent (k+n) (p * homogeneousComponent i q) =
      if n = i then p * homogeneousComponent i q else 0 := by
    rw [homogeneousComponent_of_mem (hp.mul (homogeneousComponent_isHomogeneous i q))]
    simp only [Nat.add_left_cancel_iff]
  have hc : homogeneousComponent (k+n) (p*q) = ∑ i ∈ S, homogeneousComponent (k+n) (p * homogeneousComponent i q) := by
    rw [← map_sum,← Finset.mul_sum,sum_homogeneousComponent]
  rw [hc]
  simp_rw [h]
  by_cases hn : n ∈ S
  · rw [Finset.sum_eq_single n (fun i _ hi => ite_eq_right hi.symm) (fun he => (he hn).elim),ite_eq_left rfl]
  · have hq : homogeneousComponent n q = 0 :=
      homogeneousComponent_eq_zero n q (by
        have he : ¬ n < q.totalDegree+1 := fun h => hn (Finset.mem_range.mpr h)
        omega)
    rw [hq,mul_zero]
    exact Finset.sum_eq_zero (fun i hi => ite_eq_right (show n ≠ i from fun he => hn (he.symm ▸ hi)))

omit [DecidableEq σ] in
theorem homogeneous_of_mul_fixed_homogeneous {p q : MvPolynomial σ F} {k n : ℕ}
    (hp : p.IsHomogeneous k) (hp0 : p ≠ 0) (hpq : (p*q).IsHomogeneous (k+n)) :
    q.IsHomogeneous n := by
  have h := homogeneous_component_mul_fixed_homogeneous (n := n) hp (q := q)
  rw [homogeneousComponent_eq_self hpq] at h
  have he := mul_left_cancel₀ hp0 h
  exact he.symm ▸ homogeneousComponent_isHomogeneous n q

noncomputable def homogeneousLinearMultiplication
    (ell : homogeneousSubmodule σ F 1) (n : ℕ) :
    homogeneousSubmodule σ F n →ₗ[F] homogeneousSubmodule σ F (n+1) where
  toFun p := ⟨ell.1 * p.1,by
    have h := homogeneousSubmodule_mul (σ := σ) (R := F) 1 n
    simpa only [Nat.add_comm 1 n] using h (Submodule.mul_mem_mul ell.2 p.2)⟩
  map_add' p q := Subtype.ext (mul_add _ _ _)
  map_smul' s p := Subtype.ext (mul_smul_comm _ _ _)

theorem homogeneous_linear_multiple_mem_range_iff_dvd
    (ell : homogeneousSubmodule σ F 1) (hEll : ell.1 ≠ 0) (n : ℕ)
    (p : homogeneousSubmodule σ F (n+1)) :
    p ∈ (homogeneousLinearMultiplication ell n).range ↔ ell.1 ∣ p.1 := by
  constructor
  · rintro ⟨q,hq⟩
    exact ⟨q.1,(congrArg Subtype.val hq).symm⟩
  · rintro ⟨q,hq⟩
    have hHom : (ell.1 * q).IsHomogeneous (1+n) := by
      rw [← hq]
      have hDegree : p.1.IsHomogeneous (n+1) := p.2
      simpa only [Nat.add_comm n 1] using hDegree
    exact ⟨⟨q,homogeneous_of_mul_fixed_homogeneous ell.2 hEll hHom⟩,Subtype.ext hq.symm⟩

theorem ternary_linear_residue_degree_dimension
    (ell : homogeneousSubmodule (Fin 3) F 1) (hEll : ell.1 ≠ 0) (n : ℕ) :
    finrank F (homogeneousSubmodule (Fin 3) F (n+1) ⧸ (homogeneousLinearMultiplication ell n).range) =
      n+2 := by
  have : Module.Finite F (homogeneousSubmodule (Fin 3) F (n+1)) :=
    Module.Finite.of_fg (homogeneousSubmodule_fg (Fin 3) F (n+1))
  have hInj : Function.Injective (homogeneousLinearMultiplication ell n) := by
    intro p q h
    have he := congrArg Subtype.val h
    exact Subtype.ext (mul_left_cancel₀ hEll he)
  have h := Submodule.finrank_quotient_add_finrank (homogeneousLinearMultiplication ell n).range
  rw [LinearMap.finrank_range_of_inj hInj,ternary_homogeneous_polynomial_dimension,
    ternary_homogeneous_polynomial_dimension] at h
  have he : (n+1+2).choose 2 = (n+2).choose 2 + (n+2) := by
    rw [show n+1+2 = (n+2)+1 by omega,Nat.choose_succ_succ,Nat.choose_one_right,add_comm]
  omega

theorem cleared_group_poles_force_local_divisibility {κ R : Type*}
    [Fintype κ] [DecidableEq κ] [CommRing R]
    (ell f : κ → R) (hPrime : ∀ j, Prime (ell j))
    (hDistinct : ∀ i j, i ≠ j → ¬ ell i ∣ ell j)
    (hZero : (∑ j, (∏ i ∈ Finset.univ.erase j, ell i) * f j) = 0) :
    ∀ j, ell j ∣ f j := by
  classical
  intro j
  let term (i : κ) := (∏ k ∈ Finset.univ.erase i, ell k) * f i
  have hRest : ell j ∣ ∑ i ∈ Finset.univ.erase j, term i := by
    apply Finset.dvd_sum
    intro i hi
    have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr
      ⟨(Finset.mem_erase.mp hi).1.symm,Finset.mem_univ _⟩
    exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem ell hj) _
  have hTerm : ell j ∣ term j := by
    have h := Finset.sum_erase_add (Finset.univ : Finset κ) term (Finset.mem_univ j)
    change (∑ i, term i) = 0 at hZero
    rw [hZero,add_comm] at h
    rw [eq_neg_of_add_eq_zero_left h]
    exact dvd_neg.mpr hRest
  change ell j ∣ (∏ i ∈ Finset.univ.erase j, ell i) * f j at hTerm
  refine ((hPrime j).dvd_mul.mp hTerm).resolve_left ?_
  intro h
  obtain ⟨i,hi,hd⟩ := ((hPrime j).dvd_finsetProd_iff ell).mp h
  exact hDistinct j i (Finset.mem_erase.mp hi).1.symm hd

end OctonionRank
