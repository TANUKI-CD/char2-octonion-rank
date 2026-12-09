import OctonionRank.LowerBound.SmoothJordanEE

/-! The elimination count for the subcases `(e,0)` and `(0,e)` of the Jordan twist. In affine
coordinates `(x, y)` of the nodes, one orientation equation reads `α(y) + β(y) x = 0` with
`α` cubic and `β` quadratic, both with leading coefficient `e`, and the rank-one relation reads
`L(x,y) (g + e y + e x) = k (r² + r)` with `σ r = c₀ + y + e y²` and `L` bilinear. Multiplying by
`β²` and substituting `β x = α` gives a polynomial `Φ(y)` of degree eight with leading
coefficient `k e⁴ / σ²`, vanishing at the (distinct) `y`-coordinates. -/

namespace OctonionRank

open Finset Polynomial

variable {F : Type*} [Field F]

/-- At most eight distinct parameters satisfy the eliminated relation. -/
theorem jordan_poly_count [CharP F 2] {e σ g k c0 a0 a1 a2 b0 b1 l00 l01 l10 l11 : F}
    (he : e ≠ 0) (hσ : σ ≠ 0) (hk : k ≠ 0) (S : Finset (Fin 10)) (y x r : Fin 10 → F)
    (hinj : ∀ s ∈ S, ∀ t ∈ S, y s = y t → s = t)
    (hA : ∀ t ∈ S, a0 + a1 * y t + a2 * y t ^ 2 + e * y t ^ 3 +
      x t * (b0 + b1 * y t + e * y t ^ 2) = 0)
    (hr : ∀ t ∈ S, σ * r t = c0 + y t + e * y t ^ 2)
    (hB : ∀ t ∈ S, (l00 + l01 * y t + l10 * x t + l11 * x t * y t) *
      (g + e * y t + e * x t) = k * (r t ^ 2 + r t)) : S.card ≤ 8 := by
  classical
  let βp : F[X] := C b0 + C b1 * X + C e * X ^ 2
  let αp : F[X] := C a0 + C a1 * X + C a2 * X ^ 2 + C e * X ^ 3
  let P1 : F[X] := βp * (C l00 + C l01 * X) + αp * (C l10 + C l11 * X)
  let P2 : F[X] := C (g * b0 + e * a0) + C (g * b1 + e * b0 + e * a1) * X +
    C (g * e + e * b1 + e * a2) * X ^ 2
  let Rp : F[X] := C σ⁻¹ * (C c0 + X + C e * X ^ 2)
  let Φ : F[X] := P1 * P2 + C k * ((Rp ^ 2 + Rp) * βp ^ 2)
  have dβ : βp.natDegree ≤ 2 := by simp only [βp]; compute_degree
  have dα : αp.natDegree ≤ 3 := by simp only [αp]; compute_degree
  have dP1 : P1.natDegree ≤ 4 := by
    simp only [P1]
    have d1 : (C l00 + C l01 * X : F[X]).natDegree ≤ 1 := by compute_degree
    have d2 : (C l10 + C l11 * X : F[X]).natDegree ≤ 1 := by compute_degree
    exact natDegree_add_le_of_degree_le ((natDegree_mul_le_of_le dβ d1).trans (by norm_num))
      ((natDegree_mul_le_of_le dα d2).trans (by norm_num))
  have dP2 : P2.natDegree ≤ 2 := by simp only [P2]; compute_degree
  have dR : Rp.natDegree ≤ 2 := by simp only [Rp]; compute_degree
  have dR2 : (Rp ^ 2 + Rp).natDegree ≤ 4 :=
    natDegree_add_le_of_degree_le (by
      rw [pow_two]; exact natDegree_mul_le_of_le dR dR) (dR.trans (by norm_num))
  have dβ2 : (βp ^ 2).natDegree ≤ 4 := by rw [pow_two]; exact natDegree_mul_le_of_le dβ dβ
  have hΦdeg : Φ.natDegree ≤ 8 := by
    simp only [Φ]
    refine natDegree_add_le_of_degree_le ((natDegree_mul_le_of_le dP1 dP2).trans (by norm_num))
      ((natDegree_C_mul_le _ _).trans (natDegree_mul_le_of_le dR2 dβ2))
  have hR2c : Rp.coeff 2 = σ⁻¹ * e := by simp [Rp, coeff_X]
  have hβc : βp.coeff 2 = e := by simp [βp]
  have hΦ8 : Φ.coeff 8 = k * ((σ⁻¹ * e) ^ 2 * e ^ 2) := by
    simp only [Φ, coeff_add, coeff_C_mul]
    rw [coeff_eq_zero_of_natDegree_lt ((natDegree_mul_le_of_le dP1 dP2).trans_lt (by norm_num)),
      zero_add, show 8 = 4 + 4 from rfl, coeff_mul_add_eq_of_natDegree_le dR2 dβ2, coeff_add,
      coeff_eq_zero_of_natDegree_lt (dR.trans_lt (by norm_num)), add_zero, pow_two, pow_two,
      show 4 = 2 + 2 from rfl, coeff_mul_add_eq_of_natDegree_le dR dR,
      coeff_mul_add_eq_of_natDegree_le dβ dβ, hR2c, hβc]
    ring
  have hΦ0 : Φ ≠ 0 := by
    intro h
    rw [h, coeff_zero] at hΦ8
    exact (mul_ne_zero hk (mul_ne_zero (pow_ne_zero 2 (mul_ne_zero (inv_ne_zero hσ) he))
      (pow_ne_zero 2 he))) hΦ8.symm
  have hroot : ∀ t ∈ S, y t ∈ Φ.roots.toFinset := by
    intro t ht
    rw [Multiset.mem_toFinset, mem_roots hΦ0, IsRoot.def]
    have hRv : Rp.eval (y t) = r t := by
      simp only [Rp, eval_mul, eval_C, eval_add, eval_X, eval_pow]
      rw [← hr t ht, ← mul_assoc, inv_mul_cancel₀ hσ, one_mul]
    have E1 := hA t ht
    have E2 := hB t ht
    simp only [Φ, P1, P2, αp, βp, eval_add, eval_mul, eval_C, eval_X, eval_pow, hRv]
    linear_combination (norm := char2_ring) (b0 + b1 * y t + e * y t ^ 2) ^ 2 * E2 +
      ((l10 + l11 * y t) * ((g * b0 + e * a0) + (g * b1 + e * b0 + e * a1) * y t +
        (g * e + e * b1 + e * a2) * y t ^ 2) + e * (b0 + b1 * y t + e * y t ^ 2) *
        (l00 + l01 * y t + l10 * x t + l11 * x t * y t)) * E1
  calc S.card ≤ Φ.roots.toFinset.card :=
        card_le_card_of_injOn y hroot fun s hs t ht h => hinj s hs t ht h
    _ ≤ Φ.natDegree := (Multiset.toFinset_card_le _).trans (card_roots' Φ)
    _ ≤ 8 := hΦdeg

end OctonionRank
