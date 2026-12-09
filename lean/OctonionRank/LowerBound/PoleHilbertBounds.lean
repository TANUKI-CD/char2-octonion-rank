import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Data.Int.Basic

namespace OctonionRank

/-- Twice the Hilbert polynomial of the nonnegative-degree components of
the homogeneous coordinate ring of a projective plane. -/
def planeHilbertTwice (n : ℤ) : ℤ := (n+1)*(n+2)

theorem doubled_singular_three_kernel_dimension_of_rank_seven (n : ℤ) :
    3 * planeHilbertTwice (n - 1) - planeHilbertTwice n + planeHilbertTwice (n - 2) =
      3 * planeHilbertTwice n - 10 * n - 8 := by
  unfold planeHilbertTwice
  ring

theorem doubled_singular_three_kernel_dimension_of_rank_eight (n : ℤ) :
    4 * planeHilbertTwice (n - 1) - planeHilbertTwice n + planeHilbertTwice (n - 2) =
      4 * planeHilbertTwice n - 12 * n - 10 := by
  unfold planeHilbertTwice
  ring

theorem pole_hilbert_polynomial_difference (n d s b : ℤ) :
    planeHilbertTwice (n + d) - planeHilbertTwice n - 2 * b * n - 2 * (b-1) + 2 * s * (n+1) =
      2 * (d+s-b) * n + (d*d + 3*d + 2*s - 2*b + 2) := by
  unfold planeHilbertTwice
  ring

theorem pole_hilbert_slope_nonnegative (d s b N : ℕ) (P : ℕ → ℕ)
    (h : ∀ n, N ≤ n →
      (2 * (P n : ℤ)) ≤ 2 * ((d : ℤ)+s-b) * n + ((d : ℤ)*d + 3*d + 2*s - 2*b + 2)) :
    b ≤ d+s := by
  by_contra! hNeg
  let c : ℤ := (d : ℤ)*d + 3*d + 2*s - 2*b + 2
  let n := N + c.natAbs + 1
  have hN : N ≤ n := by dsimp [n]; omega
  have hSlope : (d : ℤ)+s-b ≤ -1 := by omega
  have hMul := mul_le_mul_of_nonneg_right hSlope (show 0 ≤ (n : ℤ) by omega)
  have hc : c < (n : ℤ) := by
    have hc : c ≤ (c.natAbs : ℤ) := by omega
    dsimp [n]
    omega
  have hLower := h n hN
  change 2 * (P n : ℤ) ≤ 2 * ((d : ℤ)+s-b) * n + c at hLower
  rw [mul_assoc] at hLower
  omega

theorem pole_hilbert_bounds_after_degree_balance (d₁ d₂ s₁ s₂ b₁ b₂ N : ℕ) (P₁ P₂ : ℕ → ℕ)
    (hBalance : d₁+d₂+s₁+s₂ = b₁+b₂)
    (h₁ : ∀ n, N ≤ n →
      (2 * (P₁ n : ℤ)) ≤ 2 * ((d₁ : ℤ)+s₁-b₁) * n + ((d₁ : ℤ)*d₁ + 3*d₁ + 2*s₁ - 2*b₁ + 2))
    (h₂ : ∀ n, N ≤ n →
      (2 * (P₂ n : ℤ)) ≤ 2 * ((d₂ : ℤ)+s₂-b₂) * n + ((d₂ : ℤ)*d₂ + 3*d₂ + 2*s₂ - 2*b₂ + 2)) :
    d₁+s₁ = b₁ ∧ d₂+s₂ = b₂ ∧
      (∀ n, N ≤ n → 2 * P₁ n ≤ d₁*d₁ + d₁ + 2) ∧
      (∀ n, N ≤ n → 2 * P₂ n ≤ d₂*d₂ + d₂ + 2) := by
  have hLow₁ := pole_hilbert_slope_nonnegative d₁ s₁ b₁ N P₁ h₁
  have hLow₂ := pole_hilbert_slope_nonnegative d₂ s₂ b₂ N P₂ h₂
  have e₁ : d₁+s₁ = b₁ := by omega
  have e₂ : d₂+s₂ = b₂ := by omega
  have hEstimate (d s b : ℕ) (P : ℕ → ℕ) (e : d+s = b)
      (h : ∀ n, N ≤ n →
        (2 * (P n : ℤ)) ≤ 2 * ((d : ℤ)+s-b) * n + ((d : ℤ)*d + 3*d + 2*s - 2*b + 2)) :
      ∀ n, N ≤ n → 2 * P n ≤ d*d + d + 2 := by
    intro n hn
    have h' := h n hn
    have he : (d : ℤ)+s = b := by omega
    have hh : (d : ℤ)+s-b = 0 := sub_eq_zero.mpr he
    rw [hh,mul_zero,zero_mul,zero_add] at h'
    have hConst : (d : ℤ)*d + 3*d + 2*s - 2*b + 2 = (d : ℤ)*d+d+2 := by omega
    rw [hConst] at h'
    exact_mod_cast h'
  exact ⟨e₁,e₂,hEstimate d₁ s₁ b₁ P₁ e₁ h₁,hEstimate d₂ s₂ b₂ P₂ e₂ h₂⟩

end OctonionRank
