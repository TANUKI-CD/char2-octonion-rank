import OctonionRank.Reductions.MinimalConciseness

namespace OctonionRank

open Module
open scoped BigOperators

variable {F : Type*} [Field F] {m n k r : ℕ} {T : Tensor m n k F}

def coefficientDyad (d : Decomposition T r) (i : Fin r) : Fin n → Fin k → F :=
  fun j o => d.b i j * d.c i o

theorem coefficient_dyads_independent_of_minimal
    (d : Decomposition T r) (hr : tensorRank T = r) :
    LinearIndependent F (coefficientDyad d) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro μ hμ k₀
  by_contra h
  let a' (i : Fin r) := d.a i - (μ i / μ k₀) • d.a k₀
  have hZero : a' k₀ = 0 := by
    dsimp only [a']
    rw [div_self h,one_smul,sub_self]
  let d' : Decomposition T r := {
    a := a'
    b := d.b
    c := d.c
    coefficients x y z := by
      have hμ' := congrFun (congrFun hμ y) z
      simp only [coefficientDyad,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hμ'
      rw [d.coefficients]
      have hElt (i : Fin r) : a' i x * d.b i y * d.c i z =
          d.a i x * d.b i y * d.c i z -
            ((μ k₀)⁻¹ * d.a k₀ x) * (μ i * (d.b i y * d.c i z)) := by
        change (d.a i x - (μ i / μ k₀) * d.a k₀ x) * d.b i y * d.c i z = _
        rw [div_eq_mul_inv]
        ring
      simp_rw [hElt]
      rw [Finset.sum_sub_distrib,← Finset.mul_sum,hμ',mul_zero,sub_zero]
  }
  have hlt := tensorRank_lt_of_zero_term d' k₀ (fun x y z => by
    change a' k₀ x * d.b k₀ y * d.c k₀ z = 0
    rw [hZero,Pi.zero_apply,zero_mul,zero_mul])
  omega

end OctonionRank
