import OctonionRank.LowerBound.PairedQuadricConeCurve
import Mathlib.Algebra.Polynomial.Derivative

/-! The polynomial core of the cone–common-factor exclusion. On the cone curve
`(B, XA, A, X²A)` with `A = α₃ (X + z)²` and `B(z) ≠ 0`, the relations `(O1)`, `(O2)`, and the
cross identity `(O3)` produced by `NodeCurve.curve_cross` are incompatible: comparing value and
derivative at the double root `z` of `A` gives `δ B(z) = 0`. -/

namespace OctonionRank

open Polynomial

variable {F : Type*} [Field F]

/-- Value and derivative at the double root of the square factor. -/
theorem value_deriv_contra [CharP F 2] (B T g₁ g₂ : F[X]) (a₁ a₂ α₀ α₁ α₃ z δ : F)
    (hb : B.eval z ≠ 0) (hδ : δ ≠ 0)
    (h : B * (C a₁ * g₁ ^ 2 + C a₂ * g₂ ^ 2 + C δ * (C α₁ + X + C α₀ * X ^ 2)) +
      C α₃ * (X + C z) ^ 2 * T = 0) : False := by
  have hv := congrArg (Polynomial.eval z) h
  have hd := congrArg (fun p => (derivative p).eval z) h
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_zero] at hv
  simp only [derivative_add, derivative_mul, derivative_C, derivative_sq, derivative_X,
    derivative_X_pow, derivative_zero, eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_zero,
    eval_one, zero_mul, mul_zero, add_zero, zero_add, mul_one] at hd
  have hS : a₁ * g₁.eval z ^ 2 + a₂ * g₂.eval z ^ 2 + δ * (α₁ + z + α₀ * z ^ 2) = 0 := by
    have : B.eval z * (a₁ * g₁.eval z ^ 2 + a₂ * g₂.eval z ^ 2 + δ * (α₁ + z + α₀ * z ^ 2)) = 0 := by
      linear_combination (norm := char2_ring) hv
    exact (mul_eq_zero.mp this).resolve_left hb
  have : B.eval z * δ = 0 := by
    linear_combination (norm := char2_ring) hd - (derivative B).eval z * hS
  exact (mul_eq_zero.mp this).elim hb hδ

/-- `X² h` of degree at most two forces `h` constant. -/
theorem eq_C_of_X_sq_mul (h r : F[X]) (hr : X ^ 2 * h = r) (hd : r.natDegree ≤ 2) :
    h = C (h.coeff 0) := by
  by_cases h0 : h = 0
  · rw [h0]; simp
  · apply eq_C_of_natDegree_eq_zero
    have := natDegree_mul (pow_ne_zero 2 (X_ne_zero (R := F))) h0
    rw [natDegree_X_pow, hr] at this
    omega

namespace ConeNodes

variable (N : ConeNodes F)

theorem Cc_eq [CharP F 2] : N.Cc = C (N.α 3) * N.B + N.A * N.fp 3 := by
  unfold Cc B A; char2_ring

/-- The polynomial core of the cone–common-factor exclusion. -/
theorem cf_core [CharP F 2] [IsAlgClosed F] (hα3 : N.α 3 ≠ 0)
    (hAB : ∀ z, N.A.eval z = 0 → N.B.eval z ≠ 0)
    (p q m n mk lk : Fin 4 → F) (v δ : F) (hδ : δ ≠ 0) (P : F[X]) (hP : N.P10 = C v * P)
    (h1 : X ^ 2 * N.pol p + N.pol q = 0) (h2 : N.pol n + X * N.pol m = 0)
    (h3 : N.pol p * N.pol mk ^ 2 + N.pol lk * N.pol m ^ 2 = P * C δ) : False := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (N.α 2 / N.α 3) (by norm_num : 0 < 2)
  have hz' : N.α 3 * z ^ 2 = N.α 2 := by rw [hz]; field_simp
  have hAe := N.A_eq hz'
  have hAz : N.A.eval z = 0 := by
    rw [hAe]; simp only [eval_mul, eval_C, eval_pow, eval_add, eval_X]; char2_ring
  have hb := hAB z hAz
  have hY : (X + C z : F[X]) ≠ 0 := X_add_C_ne_zero z
  have hA0 : N.A ≠ 0 := by rw [hAe]; exact mul_ne_zero (C_ne_zero.mpr hα3) (pow_ne_zero 2 hY)
  simp only [pol] at h1 h2 h3
  set ga : F[X] := C (p 1) * X + C (p 2) + C (p 3) * X ^ 2 with hga
  set gb : F[X] := C (q 1) * X + C (q 2) + C (q 3) * X ^ 2 with hgb
  set gm : F[X] := C (m 1) * X + C (m 2) + C (m 3) * X ^ 2 with hgm
  set gn : F[X] := C (n 1) * X + C (n 2) + C (n 3) * X ^ 2 with hgn
  set gk : F[X] := C (mk 1) * X + C (mk 2) + C (mk 3) * X ^ 2 with hgk
  set gl : F[X] := C (lk 1) * X + C (lk 2) + C (lk 3) * X ^ 2 with hgl
  -- (U1): the first relation
  have hq0 : q 0 = p 0 * z ^ 2 := by
    have := congrArg (Polynomial.eval z) h1
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow, hAz, zero_mul, mul_zero, add_zero,
      eval_zero] at this
    have : N.B.eval z * (q 0 - p 0 * z ^ 2) = 0 := by linear_combination (norm := char2_ring) this
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hb)
  obtain ⟨t, ht⟩ : ∃ t, t * N.α 3 = p 0 := ⟨p 0 / N.α 3, div_mul_cancel₀ _ hα3⟩
  have hk : C t * N.A = C (p 0) * X ^ 2 + C (q 0) := by
    rw [hAe, hq0, ← ht]; simp only [C_mul, C_pow]; char2_ring
  have hrel : C t * N.B + X ^ 2 * ga + gb = 0 := by
    have e : N.A * (C t * N.B + X ^ 2 * ga + gb) = 0 := by
      linear_combination (norm := char2_ring) h1 + N.B * hk
    exact (mul_eq_zero.mp e).resolve_left hA0
  have hX2 : X ^ 2 * (ga + C t * N.fp 3) = C t * N.fp 2 + gb := by
    have hB : N.B = N.fp 2 + X ^ 2 * N.fp 3 := rfl
    rw [hB] at hrel; linear_combination (norm := char2_ring) hrel
  have hdeg : (C t * N.fp 2 + gb).natDegree ≤ 2 :=
    natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans (N.fp_natDegree 2))
      (by rw [hgb]; compute_degree)
  obtain ⟨ε, hε⟩ : ∃ ε, ga + C t * N.fp 3 = C ε := ⟨_, eq_C_of_X_sq_mul _ _ hX2 hdeg⟩
  have hpp : C (p 0) * N.B + N.A * ga = C t * N.Cc + C ε * N.A := by
    rw [Cc_eq, ← ht, C_mul]
    linear_combination (norm := char2_ring) N.A * hε
  -- (U2): the second relation
  have hn0 : n 0 = m 0 * z := by
    have := congrArg (Polynomial.eval z) h2
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow, hAz, zero_mul, mul_zero, add_zero,
      eval_zero] at this
    have : N.B.eval z * (n 0 - m 0 * z) = 0 := by linear_combination (norm := char2_ring) this
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hb)
  have hm0 : m 0 = 0 := by
    have e : (X + C z) * (C (m 0) * N.B + C (N.α 3) * (X + C z) * (gn + X * gm)) = 0 := by
      have h2' := h2
      rw [hAe, hn0, C_mul] at h2'
      linear_combination (norm := char2_ring) h2'
    have e2 := congrArg (Polynomial.eval z) ((mul_eq_zero.mp e).resolve_left hY)
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_zero] at e2
    have : m 0 * N.B.eval z = 0 := by linear_combination (norm := char2_ring) e2
    exact (mul_eq_zero.mp this).resolve_right hb
  have hpm : C (m 0) * N.B + N.A * gm = N.A * gm := by rw [hm0, C_0, zero_mul, zero_add]
  -- the cross identity modulo `A²`
  have E : C v * ((C t * N.Cc + C ε * N.A) * (C (mk 0) * N.B + N.A * gk) ^ 2 +
      (C (lk 0) * N.B + N.A * gl) * (N.A * gm) ^ 2) = C δ * N.P10 := by
    rw [← hpp, ← hpm, h3, hP]; ring
  unfold P10 at E
  set G := C v * (C t * N.Cc + C ε * N.A) * gk ^ 2 + C v * (C (lk 0) * N.B + N.A * gl) * gm ^ 2 +
    C δ * (N.Nj 1 + X * N.B + X ^ 2 * N.Nj 0) with hG
  have hBK : N.B ^ 2 * (C (v * t * mk 0 ^ 2 + δ) * N.Cc + C (v * ε * mk 0 ^ 2) * N.A) +
      N.A ^ 2 * G = 0 := by
    rw [hG]; simp only [C_add, C_mul, C_pow]; linear_combination (norm := char2_ring) E
  have hK1 : v * t * mk 0 ^ 2 + δ = 0 := by
    have := congrArg (Polynomial.eval z) hBK
    rw [Cc_eq] at this
    simp only [eval_add, eval_mul, eval_pow, eval_C, hAz, eval_zero] at this
    have : (N.B.eval z) ^ 3 * N.α 3 * (v * t * mk 0 ^ 2 + δ) = 0 := by
      linear_combination this
    rcases mul_eq_zero.mp this with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd (pow_eq_zero_iff (by norm_num) |>.mp h) hb
      · exact absurd h hα3
    · exact h
  rw [hK1, C_0, zero_mul, zero_add] at hBK
  have hK3 : C (v * ε * mk 0 ^ 2) * N.B ^ 2 + N.A * G = 0 := by
    have e : N.A * (C (v * ε * mk 0 ^ 2) * N.B ^ 2 + N.A * G) = 0 := by linear_combination hBK
    exact (mul_eq_zero.mp e).resolve_left hA0
  have hvε : v * ε * mk 0 ^ 2 = 0 := by
    have := congrArg (Polynomial.eval z) hK3
    simp only [eval_add, eval_mul, eval_pow, eval_C, hAz, zero_mul, add_zero, eval_zero] at this
    exact (mul_eq_zero.mp this).resolve_right (pow_ne_zero 2 hb)
  rw [hvε, C_0, zero_mul, zero_add] at hK3
  have hG0 : G = 0 := (mul_eq_zero.mp hK3).resolve_left hA0
  apply value_deriv_contra N.B (C v * (C t * N.fp 3 + C ε) * gk ^ 2 + C v * gl * gm ^ 2 +
      C δ * (N.fp 1 + X ^ 2 * N.fp 0)) gk gm (v * t * N.α 3) (v * lk 0) (N.α 0) (N.α 1) (N.α 3)
    z δ hb hδ
  rw [← hAe]
  rw [hG, Cc_eq] at hG0
  simp only [Nj] at hG0
  simp only [C_mul]
  linear_combination (norm := char2_ring) hG0

end ConeNodes

end OctonionRank
