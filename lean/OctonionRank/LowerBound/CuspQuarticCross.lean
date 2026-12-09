import OctonionRank.Core
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin

/-! The generalized cross product of three covectors in a four-dimensional space: the vector of
signed `3 × 3` minors.  It is orthogonal to the three covectors, alternating and multilinear,
commutes with ring homomorphisms, and spans the common kernel when it is nonzero. -/

namespace OctonionRank

section Ring

variable {R : Type*} [CommRing R]

/-- The cofactors of the last row of the `4 × 4` matrix with rows `u, v, w, *`. -/
def cross3 (u v w : Fin 4 → R) : Fin 4 → R :=
  ![-(u 1 * v 2 * w 3) + u 1 * v 3 * w 2 + u 2 * v 1 * w 3 - u 2 * v 3 * w 1 - u 3 * v 1 * w 2
      + u 3 * v 2 * w 1,
    u 0 * v 2 * w 3 - u 0 * v 3 * w 2 - u 2 * v 0 * w 3 + u 2 * v 3 * w 0 + u 3 * v 0 * w 2
      - u 3 * v 2 * w 0,
    -(u 0 * v 1 * w 3) + u 0 * v 3 * w 1 + u 1 * v 0 * w 3 - u 1 * v 3 * w 0 - u 3 * v 0 * w 1
      + u 3 * v 1 * w 0,
    u 0 * v 1 * w 2 - u 0 * v 2 * w 1 - u 1 * v 0 * w 2 + u 1 * v 2 * w 0 + u 2 * v 0 * w 1
      - u 2 * v 1 * w 0]

/-- Pairing of a covector with a vector of ring elements. -/
def pair (a z : Fin 4 → R) : R := ∑ k, a k * z k

theorem pair_eq (a z : Fin 4 → R) : pair a z = a 0 * z 0 + a 1 * z 1 + a 2 * z 2 + a 3 * z 3 := by
  simp [pair, Fin.sum_univ_succ]; ring

theorem pair_cross_left (u v w : Fin 4 → R) : pair u (cross3 u v w) = 0 := by
  rw [pair_eq]; simp [cross3]; ring

theorem pair_cross_mid (u v w : Fin 4 → R) : pair v (cross3 u v w) = 0 := by
  rw [pair_eq]; simp [cross3]; ring

theorem pair_cross_right (u v w : Fin 4 → R) : pair w (cross3 u v w) = 0 := by
  rw [pair_eq]; simp [cross3]; ring

/-- Cross products commute with ring homomorphisms. -/
theorem cross3_map {S : Type*} [CommRing S] (f : R →+* S) (u v w : Fin 4 → R) (k : Fin 4) :
    f (cross3 u v w k) = cross3 (fun i => f (u i)) (fun i => f (v i)) (fun i => f (w i)) k := by
  fin_cases k <;> simp [cross3, map_sub, map_add, map_mul, map_neg]

/-- Row operations: adding multiples of the first row to the others. -/
theorem cross3_row_ops (u v w : Fin 4 → R) (a b : R) (k : Fin 4) :
    cross3 u (fun i => v i - a * u i) (fun i => w i - b * u i) k = cross3 u v w k := by
  fin_cases k <;> simp [cross3] <;> ring

/-- Adding multiples of the first two rows to the third. -/
theorem cross3_row_ops3 (u v w : Fin 4 → R) (a b : R) (k : Fin 4) :
    cross3 u v (fun i => w i - a * u i - b * v i) k = cross3 u v w k := by
  fin_cases k <;> simp [cross3] <;> ring

/-- Scaling the second and third rows. -/
theorem cross3_smul23 (u v w : Fin 4 → R) (a b : R) (k : Fin 4) :
    cross3 u (fun i => a * v i) (fun i => b * w i) k = a * b * cross3 u v w k := by
  fin_cases k <;> simp [cross3] <;> ring

/-- Scaling the third row. -/
theorem cross3_smul3 (u v w : Fin 4 → R) (b : R) (k : Fin 4) :
    cross3 u v (fun i => b * w i) k = b * cross3 u v w k := by
  fin_cases k <;> simp [cross3] <;> ring

/-- Expansion of a cross product of rows `a + x² b`, `c + x d`, `e + x f`. -/
theorem cross3_expand (a b c d e f : Fin 4 → R) (x : R) (k : Fin 4) :
    cross3 (fun i => a i + x ^ 2 * b i) (fun i => c i + x * d i) (fun i => e i + x * f i) k =
      cross3 a c e k + x * (cross3 a d e k + cross3 a c f k) +
      x ^ 2 * (cross3 b c e k + cross3 a d f k) + x ^ 3 * (cross3 b d e k + cross3 b c f k) +
      x ^ 4 * cross3 b d f k := by
  fin_cases k <;> simp [cross3] <;> ring

/-- The Cramer identity: a vector killed by `u, v, w` satisfies
`crossₖ zᵢ = zₖ crossᵢ`. -/
theorem cross3_cramer (u v w z : Fin 4 → R) (hu : pair u z = 0) (hv : pair v z = 0)
    (hw : pair w z = 0) (i k : Fin 4) : cross3 u v w k * z i = z k * cross3 u v w i := by
  rw [pair_eq] at hu hv hw
  fin_cases i <;> fin_cases k <;> simp [cross3]
  · ring
  · linear_combination (v 2*w 3 - v 3*w 2) * hu + (-u 2*w 3 + u 3*w 2) * hv + (u 2*v 3 - u 3*v 2) * hw
  · linear_combination (-v 1*w 3 + v 3*w 1) * hu + (u 1*w 3 - u 3*w 1) * hv + (-u 1*v 3 + u 3*v 1) * hw
  · linear_combination (v 1*w 2 - v 2*w 1) * hu + (-u 1*w 2 + u 2*w 1) * hv + (u 1*v 2 - u 2*v 1) * hw
  · linear_combination (-v 2*w 3 + v 3*w 2) * hu + (u 2*w 3 - u 3*w 2) * hv + (-u 2*v 3 + u 3*v 2) * hw
  · ring
  · linear_combination (v 0*w 3 - v 3*w 0) * hu + (-u 0*w 3 + u 3*w 0) * hv + (u 0*v 3 - u 3*v 0) * hw
  · linear_combination (-v 0*w 2 + v 2*w 0) * hu + (u 0*w 2 - u 2*w 0) * hv + (-u 0*v 2 + u 2*v 0) * hw
  · linear_combination (v 1*w 3 - v 3*w 1) * hu + (-u 1*w 3 + u 3*w 1) * hv + (u 1*v 3 - u 3*v 1) * hw
  · linear_combination (-v 0*w 3 + v 3*w 0) * hu + (u 0*w 3 - u 3*w 0) * hv + (-u 0*v 3 + u 3*v 0) * hw
  · ring
  · linear_combination (v 0*w 1 - v 1*w 0) * hu + (-u 0*w 1 + u 1*w 0) * hv + (u 0*v 1 - u 1*v 0) * hw
  · linear_combination (-v 1*w 2 + v 2*w 1) * hu + (u 1*w 2 - u 2*w 1) * hv + (-u 1*v 2 + u 2*v 1) * hw
  · linear_combination (v 0*w 2 - v 2*w 0) * hu + (-u 0*w 2 + u 2*w 0) * hv + (u 0*v 2 - u 2*v 0) * hw
  · linear_combination (-v 0*w 1 + v 1*w 0) * hu + (u 0*w 1 - u 1*w 0) * hv + (-u 0*v 1 + u 1*v 0) * hw
  · ring


end Ring

end OctonionRank
