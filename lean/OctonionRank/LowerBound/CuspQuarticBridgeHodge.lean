import OctonionRank.LowerBound.CuspQuarticBridgeSide

/-! Hodge partners.  For `a ⊥ b`, a minus covector `ψ ⊥ b`, and a vector `w` with `b · w = 1`,
the minus block entry at `(a, ψ)` equals the plus block entry at `(b, ν)` with
`ν = cross3 w a ψ`, for every element of the Zorn six-space. -/

namespace OctonionRank

variable {F : Type*} [Field F]

theorem hodge_partner [CharP F 2] (v : Vec 6 F) (a p b w : Vec 4 F) (hba : dot b a = 0)
    (hbp : dot b p = 0) (hbw : dot b w = 1) :
    bil (zornAltMinus v) a p = bil (zornAltPlus v) b (cross3 w a p) := by
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  simp only [dot, Fin.sum_univ_four] at hba hbp hbw
  simp only [bil, Fin.sum_univ_four]
  simp [zornAltMinus, zornAltPlus, cross3]
  linear_combination (p 0*v 0*w 1 + p 0*v 1*w 2 + p 0*v 2*w 3 + p 1*v 0*w 0 + p 1*v 4*w 3 + p 1*v 5*w 2 + p 2*v 1*w 0 + p 2*v 3*w 3 + p 2*v 5*w 1 + p 3*v 2*w 0 + p 3*v 3*w 2 + p 3*v 4*w 1) * hba + (a 0*v 0*w 1 + a 0*v 1*w 2 + a 0*v 2*w 3 + a 1*v 0*w 0 + a 1*v 4*w 3 + a 1*v 5*w 2 + a 2*v 1*w 0 + a 2*v 3*w 3 + a 2*v 5*w 1 + a 3*v 2*w 0 + a 3*v 3*w 2 + a 3*v 4*w 1) * hbp -
    (a 0 * (0 * p 0 + v 0 * p 1 + v 1 * p 2 + v 2 * p 3) +
      a 1 * (v 0 * p 0 + 0 * p 1 + -v 5 * p 2 + v 4 * p 3) +
      a 2 * (v 1 * p 0 + v 5 * p 1 + 0 * p 2 + -v 3 * p 3) +
      a 3 * (v 2 * p 0 + -v 4 * p 1 + v 3 * p 2 + 0 * p 3)) * hbw + (-a 0*b 0*p 0*v 0*w 1 - a 0*b 0*p 0*v 1*w 2 - a 0*b 0*p 0*v 2*w 3 - a 0*b 0*p 1*v 5*w 2 - a 0*b 0*p 2*v 3*w 3 - a 0*b 0*p 3*v 4*w 1 - a 1*b 0*p 0*v 4*w 3 - a 1*b 0*p 2*v 5*w 0 + a 1*b 0*p 3*v 4*w 0 - a 1*b 1*p 0*v 1*w 2 - a 1*b 1*p 0*v 2*w 3 - a 1*b 1*p 1*v 0*w 0 - a 1*b 1*p 1*v 4*w 3 - a 1*b 1*p 1*v 5*w 2 - a 1*b 1*p 2*v 5*w 1 - a 1*b 1*p 3*v 3*w 2 + a 1*b 2*p 0*v 0*w 2 - a 1*b 2*p 2*v 0*w 0 - a 1*b 2*p 2*v 5*w 2 + a 1*b 3*p 0*v 0*w 3 - a 1*b 3*p 3*v 0*w 0 - a 1*b 3*p 3*v 5*w 2 - a 2*b 0*p 0*v 5*w 1 + a 2*b 0*p 1*v 5*w 0 - a 2*b 0*p 3*v 3*w 0 + a 2*b 1*p 0*v 1*w 1 - a 2*b 1*p 1*v 1*w 0 - a 2*b 1*p 1*v 3*w 3 - a 2*b 2*p 0*v 0*w 1 - a 2*b 2*p 0*v 2*w 3 - a 2*b 2*p 1*v 4*w 3 - a 2*b 2*p 2*v 1*w 0 - a 2*b 2*p 2*v 3*w 3 - a 2*b 2*p 2*v 5*w 1 - a 2*b 2*p 3*v 3*w 2 + a 2*b 3*p 0*v 1*w 3 - a 2*b 3*p 3*v 1*w 0 - a 2*b 3*p 3*v 3*w 3 - a 3*b 0*p 0*v 3*w 2 - a 3*b 0*p 1*v 4*w 0 + a 3*b 0*p 2*v 3*w 0 + a 3*b 1*p 0*v 2*w 1 - a 3*b 1*p 1*v 2*w 0 - a 3*b 1*p 1*v 4*w 1 + a 3*b 2*p 0*v 2*w 2 - a 3*b 2*p 2*v 2*w 0 - a 3*b 2*p 2*v 4*w 1 - a 3*b 3*p 0*v 0*w 1 - a 3*b 3*p 0*v 1*w 2 - a 3*b 3*p 1*v 4*w 3 - a 3*b 3*p 2*v 5*w 1 - a 3*b 3*p 3*v 2*w 0 - a 3*b 3*p 3*v 3*w 2 - a 3*b 3*p 3*v 4*w 1) * h2

end OctonionRank
