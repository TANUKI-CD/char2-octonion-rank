import Mathlib.Data.Nat.Basic
import Lean.Elab.Tactic.Omega

namespace OctonionRank

/-- Arithmetic part of the smooth-conic root graph reduction.
The inputs are the counts of vertices of degrees 2, 3, 4, and 8.
The implications record the restrictions on edges and special cuts. -/
theorem smoothRootCounts
    (u v w h : ℕ)
    (degreeSum : 2 * u + 3 * v + 4 * w + 8 * h = 24)
    (hasQuartic : 1 ≤ w)
    (oneQuartic : w = 1 → u + 2 * v ≤ 4)
    (twoQuartic : w = 2 → v = 0 ∧ u ≤ 4)
    (largeQuartic : 3 ≤ w → u = 0 ∧ v = 0)
    (noPureQuartic : h = 0 → u = 0 → v = 0 → False)
    (noSaturatedQuartic : h = 1 → w = 2 → u = 4 → v = 0 → False)
    (noFourQuartic : h = 1 → w = 4 → False)
    (twoOctic : h = 2 → u = 0 ∧ v = 0) :
    u = 0 ∧ v = 0 ∧ w = 2 ∧ h = 2 := by
  have hmax : h ≤ 2 := by omega
  have hmin : 2 ≤ h := by
    by_cases hlt : 2 ≤ h
    · exact hlt
    exfalso
    by_cases h1 : w = 1
    · have := oneQuartic h1
      omega
    by_cases h2 : w = 2
    · obtain ⟨hv, hu⟩ := twoQuartic h2
      have hEq : h = 1 := by omega
      have huEq : u = 4 := by omega
      exact noSaturatedQuartic hEq h2 huEq hv
    obtain ⟨hu, hv⟩ := largeQuartic (by omega)
    by_cases h0 : h = 0
    · exact noPureQuartic h0 hu hv
    · exact noFourQuartic (by omega) (by omega)
  have heq : h = 2 := by omega
  obtain ⟨hu, hv⟩ := twoOctic heq
  exact ⟨hu, hv, by omega, heq⟩

end OctonionRank
