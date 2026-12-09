import OctonionRank.LowerBound.CoincidentReducePoly

/-! The degenerate branch of the coincident-scroll reduction: all four polar roots `lA, lB, mA, mB`
lie in the shared plane `⟨xA, xB⟩`.  At most two labels are killed by `xA` and `xB`, at most three
labels share a parameter, and at every other label the parameter is a common root of the two
cubics `Φ`, `Ψ` describing when `c₂(τ)` resp. `c₃(τ)` is proportional to `c₁(τ)`.  Hence the
cubics have three distinct common roots, so they are proportional, and then `(mA, mB)` is a
multiple of `(lA, lB)`. -/

namespace OctonionRank

open Classical

variable {F : Type*} [Field F]

/-- A quadratic with three distinct roots is zero. -/
theorem quad_zero_of_three {c0 c1 c2 e1 e2 e3 : F} (h12 : e1 ≠ e2) (h13 : e1 ≠ e3)
    (h23 : e2 ≠ e3) (h1 : c0 + c1 * e1 + c2 * e1 ^ 2 = 0) (h2 : c0 + c1 * e2 + c2 * e2 ^ 2 = 0)
    (h3 : c0 + c1 * e3 + c2 * e3 ^ 2 = 0) : c0 = 0 ∧ c1 = 0 ∧ c2 = 0 := by
  have k12 : c1 + c2 * (e1 + e2) = 0 := by
    have := mul_left_cancel₀ (sub_ne_zero.mpr h12)
      (show (e1 - e2) * (c1 + c2 * (e1 + e2)) = (e1 - e2) * 0 by linear_combination h1 - h2)
    exact this
  have k13 : c1 + c2 * (e1 + e3) = 0 := by
    have := mul_left_cancel₀ (sub_ne_zero.mpr h13)
      (show (e1 - e3) * (c1 + c2 * (e1 + e3)) = (e1 - e3) * 0 by linear_combination h1 - h3)
    exact this
  have hc2 : c2 = 0 := by
    have := mul_left_cancel₀ (sub_ne_zero.mpr h23)
      (show (e2 - e3) * c2 = (e2 - e3) * 0 by linear_combination k12 - k13)
    exact this
  have hc1 : c1 = 0 := by rw [hc2] at k12; linear_combination k12
  refine ⟨?_, hc1, hc2⟩
  rw [hc1, hc2] at h1
  linear_combination h1

namespace CuspCore

variable (D : CuspCore F)

/-- At most three labels share a parameter. -/
theorem card_same_param (e : F) (U : Finset (Fin 10)) :
    (U.filter fun t => D.τ t = e).card ≤ 3 := by
  by_contra h
  push Not at h
  exact D.kill_four (D.c1_ne_zero e) (S := U.filter fun t => D.τ t = e) (by omega) fun t ht => by
    rw [(Finset.mem_filter.mp ht).2.symm]
    exact D.pair_c1 t

theorem card_other_param (e : F) (U : Finset (Fin 10)) :
    U.card - 3 ≤ (U \ U.filter fun t => D.τ t = e).card := by
  rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
  have h2 := D.card_same_param e U
  omega

/-- At most two labels are killed by `xA` (and hence by `xB`). -/
theorem card_xA_zero : (Finset.univ.filter fun t => dot D.xA (D.r t) = 0).card ≤ 2 := by
  have hu : LinearIndependent F ![D.xA, D.xB] := by
    have h := D.indepM.comp ![0, 1] (by decide)
    convert h using 1
    funext i; fin_cases i <;> rfl
  have := kill_card (m := 2) (by norm_num) (by norm_num) D.r
    (fun l hl S hS hz => hl (D.four l S hS hz)) ![D.xA, D.xB] hu
    (Finset.univ.filter fun t => dot D.xA (D.r t) = 0) (by
      intro t ht i
      have hx := (Finset.mem_filter.mp ht).2
      fin_cases i
      · exact hx
      · have := D.par1 t
        simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [hx, mul_zero, add_zero] at this
        exact this)
  simpa using this

/-- Three labels off `ker xA` with pairwise distinct parameters. -/
theorem three_params : ∃ t1 t2 t3 : Fin 10, dot D.xA (D.r t1) ≠ 0 ∧ dot D.xA (D.r t2) ≠ 0 ∧
    dot D.xA (D.r t3) ≠ 0 ∧ D.τ t1 ≠ D.τ t2 ∧ D.τ t1 ≠ D.τ t3 ∧ D.τ t2 ≠ D.τ t3 := by
  have hU : 8 ≤ (Finset.univ \ Finset.univ.filter fun t => dot D.xA (D.r t) = 0).card := by
    rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
    have h2 := D.card_xA_zero
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨t1, ht1⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by norm_num) hU)
  have hU1 := D.card_other_param (D.τ t1)
    (Finset.univ \ Finset.univ.filter fun t => dot D.xA (D.r t) = 0)
  obtain ⟨t2, ht2⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by omega) hU1)
  have hU2 := D.card_other_param (D.τ t2)
    ((Finset.univ \ Finset.univ.filter fun t => dot D.xA (D.r t) = 0) \
      (Finset.univ \ Finset.univ.filter fun t => dot D.xA (D.r t) = 0).filter
        fun t => D.τ t = D.τ t1)
  obtain ⟨t3, ht3⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by omega) hU2)
  simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at ht1 ht2 ht3
  exact ⟨t1, t2, t3, ht1, ht2.1, ht3.1.1, fun h => ht2.2 ⟨ht2.1, h.symm⟩,
    fun h => ht3.1.2 ⟨ht3.1.1, h.symm⟩, fun h => ht3.2 ⟨ht3.1, h.symm⟩⟩

theorem dot_two (g0 g1 : F) (u v r : Vec 4 F) :
    dot (g0 • u + g1 • v) r = g0 * dot u r + g1 * dot v r := by
  simp only [dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The parameter of a label off `ker xA` is a root of the cubic of a pencil `(uA, uB)` lying in
the shared plane. -/
theorem cubic_root {a0 a1 b0 b1 : F} {uA uB : Vec 4 F} (hA : uA = a0 • D.xA + a1 • D.xB)
    (hB : uB = b0 • D.xA + b1 • D.xB) {t : Fin 10}
    (hpar : dot uB (D.r t) + D.τ t * dot uA (D.r t) = 0) (hx : dot D.xA (D.r t) ≠ 0) :
    b0 + a0 * D.τ t - b1 * D.τ t ^ 2 - a1 * D.τ t ^ 3 = 0 := by
  rw [hA, hB, dot_two, dot_two] at hpar
  have h1 := D.par1 t
  have : dot D.xA (D.r t) * (b0 + a0 * D.τ t - b1 * D.τ t ^ 2 - a1 * D.τ t ^ 3) = 0 := by
    linear_combination hpar - (b1 + D.τ t * a1) * h1
  exact (mul_eq_zero.mp this).resolve_left hx

/-- The degenerate branch: if all polar roots lie in `⟨xA, xB⟩`, the minus pencil is a multiple
of the plus pencil. -/
theorem plane_prop {a0 a1 b0 b1 p0 p1 q0 q1 : F}
    (hlA : D.lA = a0 • D.xA + a1 • D.xB) (hlB : D.lB = b0 • D.xA + b1 • D.xB)
    (hmA : D.mA = p0 • D.xA + p1 • D.xB) (hmB : D.mB = q0 • D.xA + q1 • D.xB) :
    ∃ c : F, D.mA = c • D.lA ∧ D.mB = c • D.lB := by
  obtain ⟨t1, t2, t3, hx1, hx2, hx3, h12, h13, h23⟩ := D.three_params
  have rl := fun t (hx : dot D.xA (D.r t) ≠ 0) => D.cubic_root hlA hlB (D.par2 t) hx
  have rm := fun t (hx : dot D.xA (D.r t) ≠ 0) => D.cubic_root hmA hmB (D.par3 t) hx
  have hlA0 : D.lA ≠ 0 := D.indepL.ne_zero 0
  have ha1 : a1 ≠ 0 := by
    intro ha1
    obtain ⟨k0, k1, k2⟩ := quad_zero_of_three (c0 := b0) (c1 := a0) (c2 := -b1) h12 h13 h23
      (by have := rl t1 hx1; rw [ha1] at this; linear_combination this)
      (by have := rl t2 hx2; rw [ha1] at this; linear_combination this)
      (by have := rl t3 hx3; rw [ha1] at this; linear_combination this)
    apply hlA0
    rw [hlA, k1, ha1, zero_smul, zero_smul, add_zero]
  set c := p1 / a1
  have hc : p1 = c * a1 := by simp only [c]; field_simp
  obtain ⟨k0, k1, k2⟩ := quad_zero_of_three (c0 := q0 - c * b0) (c1 := p0 - c * a0)
    (c2 := -(q1 - c * b1)) h12 h13 h23
    (by linear_combination rm t1 hx1 - c * rl t1 hx1 + D.τ t1 ^ 3 * hc)
    (by linear_combination rm t2 hx2 - c * rl t2 hx2 + D.τ t2 ^ 3 * hc)
    (by linear_combination rm t3 hx3 - c * rl t3 hx3 + D.τ t3 ^ 3 * hc)
  refine ⟨c, ?_, ?_⟩
  · rw [hmA, hlA, smul_add, smul_smul, smul_smul, hc, show p0 = c * a0 by linear_combination k1]
  · rw [hmB, hlB, smul_add, smul_smul, smul_smul, show q0 = c * b0 by linear_combination k0,
      show q1 = c * b1 by linear_combination -k2]

end CuspCore

end OctonionRank
