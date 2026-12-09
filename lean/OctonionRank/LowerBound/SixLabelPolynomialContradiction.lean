import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.CharP.Basic
import Mathlib.Tactic.LinearCombination

namespace OctonionRank

open Polynomial

variable {K : Type*} [Field K] [CharP K 2]

private theorem square_add_char_two (x y : K) : (x + y)^2 = x^2 + y^2 := by
  linear_combination x*y*(CharP.cast_eq_zero K 2)

theorem six_label_scalar_identity (t f c g a h u l delta : K)
    (hLocal : (c = 0 ∧ (f = 0 ∨ f = t^2*h*a)) ∨
      ∃ s s' : K, s*s' = delta^2 ∧ (s+s')*c = t^4*h^2 ∧
        f^2 = c*(g^2*u+a^2*s) ∧ c*l^2+t^4*h^2*u = 0) :
    f^2+c*g^2*u+t^2*h*a*f+a*c*g*l+c*a^2*delta = 0 := by
  have hTwo : (2 : K) = 0 := CharP.cast_eq_zero K 2
  rcases hLocal with ⟨rfl,rfl | rfl⟩ | ⟨s,s',hProd,hSum,hF,hSplit⟩
  · simp
  · linear_combination t^4*h^2*a^2*hTwo
  · let z := f^2+c*g^2*u
    have hZ : z = c*a^2*s := by
      dsimp [z]
      linear_combination hF+c*g^2*u*hTwo
    have hArtin : s^2+(s+s')*s+delta^2 = 0 := by
      linear_combination -hProd+(s^2+s*s')*hTwo
    have hRel : z^2+t^4*h^2*a^2*z+c^2*a^4*delta^2 = 0 := by
      rw [hZ,← hSum]
      linear_combination (c*a^2)^2*hArtin
    apply eq_zero_of_pow_eq_zero (n := 2)
    change (z+t^2*h*a*f+a*c*g*l+c*a^2*delta)^2 = 0
    calc
      _ = z^2+t^4*h^2*a^2*z+c^2*a^4*delta^2 := by
        simp only [square_add_char_two]
        dsimp [z]
        linear_combination -(c*a^2*g^2)*hSplit+(c^2*a^2*g^2*l^2)*hTwo
      _ = 0 := hRel

omit [CharP K 2] in
private theorem coeff_mul_at_one (p q : K[X]) :
    (p*q).coeff 1 = p.coeff 0*q.coeff 1 + p.coeff 1*q.coeff 0 := by
  have h : Finset.antidiagonal (1 : ℕ) = {(0,1),(1,0)} := by decide
  rw [coeff_mul,h,Finset.sum_insert (by decide),Finset.sum_singleton]

private theorem coeff_square_at_one (p : K[X]) : (p^2).coeff 1 = 0 := by
  rw [pow_two,coeff_mul_at_one]
  linear_combination p.coeff 0*p.coeff 1*(CharP.cast_eq_zero K 2)

theorem six_label_polynomial_contradiction
    (points : Finset K) (f c g a h u l delta : K[X])
    (hCount : 8 < points.card)
    (df : f.natDegree ≤ 4) (dc : c.natDegree ≤ 2) (dg : g.natDegree ≤ 1)
    (da : a.natDegree ≤ 1) (dh : h.natDegree ≤ 1)
    (du : u.natDegree ≤ 4) (dl : l.natDegree ≤ 4) (dd : delta.natDegree ≤ 4)
    (hCU : (c*u).coeff 1 = 0) (hCL : (c*l).coeff 1 = 0)
    (hCD : (c*delta).coeff 1 = 0)
    (hCL0 : (c*l).coeff 0 ≠ 0) (hAG : (a*g).coeff 1 ≠ 0)
    (hLocal : ∀ t ∈ points,
      (c.eval t = 0 ∧ (f.eval t = 0 ∨ f.eval t = t^2*h.eval t*a.eval t)) ∨
      ∃ s s' : K, s*s' = (delta.eval t)^2 ∧ (s+s')*c.eval t = t^4*(h.eval t)^2 ∧
        (f.eval t)^2 = c.eval t*((g.eval t)^2*u.eval t+(a.eval t)^2*s) ∧
        c.eval t*(l.eval t)^2+t^4*(h.eval t)^2*u.eval t = 0) :
    False := by
  let p := f^2+c*g^2*u+X^2*h*a*f+a*c*g*l+c*a^2*delta
  have hX : (X : K[X]).natDegree ≤ 1 := by simp
  have hDegree : p.natDegree ≤ 8 := by
    apply natDegree_add_le_of_degree_le
    · apply natDegree_add_le_of_degree_le
      · apply natDegree_add_le_of_degree_le
        · apply natDegree_add_le_of_degree_le
          · exact natDegree_pow_le_of_le 2 df
          · exact natDegree_mul_le_of_le (natDegree_mul_le_of_le dc (natDegree_pow_le_of_le 2 dg)) du
        · exact natDegree_mul_le_of_le
            (natDegree_mul_le_of_le (natDegree_mul_le_of_le (natDegree_pow_le_of_le 2 hX) dh) da) df
      · exact natDegree_mul_le_of_le (natDegree_mul_le_of_le (natDegree_mul_le_of_le da dc) dg) dl
    · exact natDegree_mul_le_of_le (natDegree_mul_le_of_le dc (natDegree_pow_le_of_le 2 da)) dd
  have hCoeff : p.coeff 1 = (a*g).coeff 1*(c*l).coeff 0 := by
    have hX2 : (X^2 * (h*a*f)).coeff 1 = 0 := by
      rw [coeff_X_pow_mul']
      simp
    dsimp [p]
    rw [show c*g^2*u = g^2*(c*u) by ring,show X^2*h*a*f = X^2*(h*a*f) by ring,
      show a*c*g*l = (a*g)*(c*l) by ring, show c*a^2*delta = a^2*(c*delta) by ring]
    simp only [coeff_add,coeff_mul_at_one,coeff_square_at_one,hX2,hCU,hCL,hCD,
      mul_zero,zero_mul,zero_add,add_zero]
  have hp : p ≠ 0 := by
    intro hp
    rw [hp,coeff_zero] at hCoeff
    exact (mul_ne_zero hAG hCL0) hCoeff.symm
  have hRoots : points.val ⊆ p.roots := by
    intro t ht
    have hPoint : t ∈ points := Finset.mem_def.mpr ht
    apply (mem_roots hp).mpr
    simpa only [p,IsRoot,eval_add,eval_mul,eval_pow,eval_X] using
      six_label_scalar_identity t (f.eval t) (c.eval t) (g.eval t) (a.eval t) (h.eval t)
        (u.eval t) (l.eval t) (delta.eval t) (hLocal t hPoint)
  exact (not_le_of_gt hCount) ((card_le_degree_of_subset_roots hRoots).trans hDegree)

end OctonionRank
