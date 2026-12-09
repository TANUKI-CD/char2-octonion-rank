import OctonionRank.LowerBound.CoincidentG2Core
import OctonionRank.LowerBound.CoincidentG2Statement

/-! The normalized `G2` corner of `CuspCore` is impossible: `CuspCore.g2_normal_false` and the
proposition `CuspG2NormalExcluded`. -/

namespace OctonionRank

variable {F : Type*} [Field F]

theorem g2_dot_comb2 (u v x : Vec 4 F) (c d : F) :
    dot (c • u + d • v) x = c * dot u x + d * dot v x := by
  simp only [dot, Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem g2_dot_smul (u x : Vec 4 F) (c : F) : dot (c • u) x = c * dot u x := by
  simp only [dot, Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul]; ring

variable [CharP F 2] [IsAlgClosed F]

/-- The normalized `G2` corner (`τ₀ = 0`: `lB = λ xB`, `mA = λ P xA + Q lA`, `mB = λ Q xB + P lA`,
`P ≠ 0`) of the coincident-scroll case cannot occur. -/
theorem CuspCore.g2_normal_false (D : CuspCore F) (lam P Q : F) (hlam : lam ≠ 0) (hP : P ≠ 0)
    (hlB : D.lB = lam • D.xB) (hmA : D.mA = (lam * P) • D.xA + Q • D.lA)
    (hmB : D.mB = (lam * Q) • D.xB + P • D.lA) : False := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  have hxB : ∀ t, dot D.xB (D.r t) = D.τ t ^ 2 * dot D.xA (D.r t) := fun t => by
    linear_combination D.par1 t - D.τ t ^ 2 * dot D.xA (D.r t) * h2
  have hlA : ∀ t, dot D.lA (D.r t) = lam * D.τ t * dot D.xA (D.r t) := by
    intro t
    have e2 := D.par2 t
    have e3 := D.par3 t
    rw [hlB, g2_dot_smul, hxB] at e2
    rw [hmA, hmB, g2_dot_comb2, g2_dot_comb2, hxB] at e3
    set a := dot D.xA (D.r t)
    set s := D.τ t
    set u := dot D.lA (D.r t)
    have k2 : s * (u - lam * s * a) = 0 := by
      linear_combination e2 - lam * s ^ 2 * a * h2
    have k3 : (P + Q * s) * (u - lam * s * a) = 0 := by
      linear_combination e3 - (lam * Q * s ^ 2 * a + lam * P * s * a) * h2
    by_cases hs : s = 0
    · rw [hs, mul_zero, add_zero] at k3
      rw [hs]
      exact sub_eq_zero.mp ((mul_eq_zero.mp k3).resolve_left hP)
    · exact sub_eq_zero.mp ((mul_eq_zero.mp k2).resolve_left hs)
  have hmA' : ∀ t, dot D.mA (D.r t) = lam * (P + Q * D.τ t) * dot D.xA (D.r t) := fun t => by
    rw [hmA, g2_dot_comb2, hlA]; ring
  have hmB' : ∀ t, dot D.mB (D.r t) = D.τ t * dot D.mA (D.r t) := fun t => by
    linear_combination D.par3 t - D.τ t * dot D.mA (D.r t) * h2
  have hm3 : ∀ c d : F, D.m3 ≠ c • D.mA + d • D.mB := by
    intro c d h
    have := Fintype.linearIndependent_iff.mp D.indepL' ![c, d, -1] (by
      rw [Fin.sum_univ_three]; ext j
      simp [h]; ring) 2
    simp at this
  exact g2_core D.r D.four D.xA D.xB D.lA D.l3 D.x3 D.y3 D.mA D.mB D.m3 D.τ lam P Q hlam hP
    hxB hlA hmA' hmB' D.splitP D.splitM D.conicP D.indepM hm3

/-- The proposition form of `CuspCore.g2_normal_false`. -/
theorem cuspG2_normal_excluded : CuspG2NormalExcluded F :=
  fun D lam P Q hlam hP hlB hmA hmB => D.g2_normal_false lam P Q hlam hP hlB hmA hmB

end OctonionRank
