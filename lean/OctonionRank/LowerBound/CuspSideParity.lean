import OctonionRank.LowerBound.CuspSideWedge

/-! The parity argument for the residual wedge: its linear coefficients vanish.

In characteristic two a square `p²` is `expand 2` of the Frobenius twist of `p`, so it has
only even coefficients.  The odd coefficients of `∑ Lₖ² Rₖ = 0` give
`∑ (Rₖ)₁ Lₖ^{[2]} = 0`, hence the linear coefficients of the residual vanish by
independence of the polar sections. -/

namespace OctonionRank

open Module Polynomial

variable {F : Type*} [Field F] [CharP F 2]

theorem cuspSide_sq_expand (p : F[X]) : p ^ 2 = expand F 2 (p.map (frobenius F 2)) := by
  rw [← map_expand, map_frobenius_expand]

theorem cuspSide_sq_coeff_odd (p : F[X]) (n : ℕ) : (p ^ 2).coeff (2 * n + 1) = 0 := by
  rw [cuspSide_sq_expand, coeff_expand (by norm_num)]
  rw [ite_eq_right]
  omega

theorem cuspSide_sq_coeff_even (p : F[X]) (n : ℕ) : (p ^ 2).coeff (2 * n) = (p.coeff n) ^ 2 := by
  rw [cuspSide_sq_expand, coeff_expand (by norm_num), ite_eq_left (dvd_mul_right 2 n),
    Nat.mul_div_cancel_left n (by norm_num), coeff_map, frobenius_def]

omit [CharP F 2] in
/-- A polynomial of degree at most two in coefficient form. -/
theorem cuspSide_quad_form {R : F[X]} (h : R.natDegree ≤ 2) :
    R = C (R.coeff 0) + C (R.coeff 1) * X + C (R.coeff 2) * X ^ 2 := by
  ext n
  simp only [coeff_add, coeff_C_mul, coeff_C, coeff_X_pow, coeff_X]
  rcases n with _ | _ | _ | n
  · simp
  · simp
  · simp
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    simp

theorem cuspSide_odd_coeff (p : F[X]) (r0 r1 r2 : F) (n : ℕ) :
    (p ^ 2 * (C r0 + C r1 * X + C r2 * X ^ 2)).coeff (2 * n + 1) = r1 * (p.coeff n) ^ 2 := by
  have e1 : p ^ 2 * (C r0 + C r1 * X + C r2 * X ^ 2) =
      p ^ 2 * C r0 + p ^ 2 * C r1 * X + p ^ 2 * C r2 * X ^ 2 := by ring
  rw [e1, coeff_add, coeff_add, coeff_mul_C, coeff_mul_X, coeff_mul_C, coeff_mul_X_pow',
    cuspSide_sq_coeff_odd, cuspSide_sq_coeff_even]
  rcases n with _ | n
  · simp; ring
  · rw [ite_eq_left (by omega), coeff_mul_C, show 2 * (n + 1) + 1 - 2 = 2 * n + 1 by omega,
      cuspSide_sq_coeff_odd]
    ring

variable [IsAlgClosed F] {P : RegularPairedData F} {Q : CuspFrame P} {s : RegularSide F}
  {a : Vec 4 F}

namespace CuspSideData

/-- The residual of the wedge has no linear coefficients. -/
theorem residual_coeff_one (S : CuspSideData Q s.x s.y a) (ha : a ≠ 0)
    (hcf : ∀ t, PairIndependent (s.x t) (s.y t) → a ∈ Submodule.span F {s.x t, s.y t})
    (h3 : finrank F s.polarSpan = 3) {R : Fin 3 → F[X]}
    (hR : ∀ k, cuspWedge S.G S.L k = cuspP Q * R k) (hdeg : ∀ k, (R k).natDegree ≤ 2)
    (k : Fin 3) : (R k).coeff 1 = 0 := by
  have hsum := S.residual_contract_L hR
  rw [Finset.sum_congr rfl fun k _ => by rw [cuspSide_quad_form (hdeg k)]] at hsum
  choose w hw using fun k => IsAlgClosed.exists_pow_nat_eq ((R k).coeff 1) (by norm_num : 0 < 2)
  have hcoef : ∀ n, ∑ k, w k * (S.L k).coeff n = 0 := by
    intro n
    have h := congrArg (fun p => p.coeff (2 * n + 1)) hsum
    simp only [finsetSum_coeff, cuspSide_odd_coeff, coeff_zero] at h
    have hsq : (∑ k, w k * (S.L k).coeff n) ^ 2 = 0 := by
      rw [← h]
      simp only [Fin.sum_univ_three, ← hw]
      linear_combination (w 0 * (S.L 0).coeff n * (w 1 * (S.L 1).coeff n) +
        w 0 * (S.L 0).coeff n * (w 2 * (S.L 2).coeff n) +
        w 1 * (S.L 1).coeff n * (w 2 * (S.L 2).coeff n)) * cuspSide_two (F := F)
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hsq
  have hw0 := S.l_indep ha hcf h3 w (by
    ext n
    simp only [finsetSum_coeff, coeff_C_mul, coeff_zero]
    exact hcoef n)
  rw [← hw k, hw0]
  simp

end CuspSideData

end OctonionRank
