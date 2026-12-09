import OctonionRank.LowerBound.CoincidentG2Cases

/-! The `G2` corner at the level of label values.  Ten labels in general position; at every label
`xB = τ² xA`, `lA = λ τ xA`, `mA = λ (P + Q τ) xA`, `mB = τ mA`, together with the plus and minus
split relations, the plus conic condition, the independence of the diagonal roots, and the
independence of `m₃` from `mA, mB`.  The configuration is impossible. -/

namespace OctonionRank

open Polynomial

variable {F : Type*} [Field F]

theorem g2_dot_sub_comb3 (w u0 u1 u2 x : Vec 4 F) (c0 c1 c2 : F) :
    dot (w - (c0 • u0 + c1 • u1 + c2 • u2)) x =
      dot w x - (c0 * dot u0 x + c1 * dot u1 x + c2 * dot u2 x) := by
  simp only [dot, Fin.sum_univ_four, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem g2_dot_sub_comb2 (w u0 u1 x : Vec 4 F) (c0 c1 : F) :
    dot (w - (c0 • u0 + c1 • u1)) x = dot w x - (c0 * dot u0 x + c1 * dot u1 x) := by
  simp only [dot, Fin.sum_univ_four, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Two covectors in the span of `xA, xB, lA` contradict the independence of `xA, xB, x₃, y₃`. -/
theorem g2_indepM_false {xA xB lA x3 y3 : Vec 4 F} (indepM : LinearIndependent F ![xA, xB, x3, y3])
    {a0 a1 a2 b0 b1 b2 : F} (hx : x3 = a0 • xA + a1 • xB + a2 • lA)
    (hy : y3 = b0 • xA + b1 • xB + b2 • lA) : False := by
  rw [Fintype.linearIndependent_iff] at indepM
  by_cases ha : a2 = 0
  · have h := indepM ![-a0, -a1, 1, 0] (by
      rw [Fin.sum_univ_four]; ext j
      simp [hx, ha]; ring) 2
    simp at h
  · have h := indepM ![-(b2 * a0 - a2 * b0), -(b2 * a1 - a2 * b1), b2, -a2] (by
      rw [Fin.sum_univ_four]; ext j
      simp [hx, hy]; ring) 3
    simp at h
    exact ha h

/-- Evaluation of a polynomial of degree at most two. -/
theorem g2_eval_two {k : F[X]} (hk : k.natDegree ≤ 2) (s : F) :
    k.eval s = k.coeff 0 + k.coeff 1 * s + k.coeff 2 * s ^ 2 := by
  rw [eval_eq_sum_range' (show k.natDegree < 3 by omega)]
  simp [Finset.sum_range_succ]

theorem g2_eval_one {k : F[X]} (hk : k.natDegree ≤ 1) (s : F) :
    k.eval s = k.coeff 0 + k.coeff 1 * s := by
  rw [eval_eq_sum_range' (show k.natDegree < 2 by omega)]
  simp [Finset.sum_range_succ]

variable [CharP F 2] [IsAlgClosed F]

/-- The `G2` corner is impossible (label-level form). -/
theorem g2_core (r : Fin 10 → Vec 4 F)
    (four : ∀ (c : Vec 4 F) (S : Finset (Fin 10)), S.card = 4 → (∀ t ∈ S, dot c (r t) = 0) → c = 0)
    (xA xB lA l3 x3 y3 mA mB m3 : Vec 4 F) (τ : Fin 10 → F) (lam P Q : F)
    (hlam : lam ≠ 0) (hP : P ≠ 0)
    (hxB : ∀ t, dot xB (r t) = τ t ^ 2 * dot xA (r t))
    (hlA : ∀ t, dot lA (r t) = lam * τ t * dot xA (r t))
    (hmA : ∀ t, dot mA (r t) = lam * (P + Q * τ t) * dot xA (r t))
    (hmB : ∀ t, dot mB (r t) = τ t * dot mA (r t))
    (splitP : ∀ t, dot xA (r t) * dot l3 (r t) ^ 2 = dot x3 (r t) * dot lA (r t) ^ 2)
    (splitM : ∀ t, dot xA (r t) * dot m3 (r t) ^ 2 = dot y3 (r t) * dot mA (r t) ^ 2)
    (conicP : ∀ a b c d e f : F, (∀ t, a * dot xA (r t) ^ 2 + b * dot xB (r t) ^ 2 +
      c * dot x3 (r t) ^ 2 + d * (dot xA (r t) * dot xB (r t)) +
      e * (dot xA (r t) * dot x3 (r t)) + f * (dot xB (r t) * dot x3 (r t)) = 0) →
      a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0)
    (indepM : LinearIndependent F ![xA, xB, x3, y3])
    (hm3 : ∀ c d : F, m3 ≠ c • mA + d • mB) : False := by
  classical
  have hgen : ∀ l : Vec 4 F, l ≠ 0 → ∀ S : Finset (Fin 10), S.card = 4 →
      (∀ t ∈ S, dot l (r t) = 0) → False := fun l hl0 S hS hz => hl0 (four l S hS hz)
  have hxA0 : xA ≠ 0 := by simpa using indepM.ne_zero 0
  have hsh : ∀ e : F, xB - e • xA ≠ 0 := fun e => by
    simpa using (g2_indep_shift2 indepM e 0).ne_zero 0
  -- the basis `xA, xB, lA, l₃`
  have hb : LinearIndependent F ![xA, xB, lA, l3] := by
    by_contra hdep
    rw [Fintype.not_linearIndependent_iff] at hdep
    obtain ⟨g, hg, i, hi⟩ := hdep
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at hg
    by_cases h3 : g 3 = 0
    · refine g2_dependent_false r four xA xB lA τ lam hlam hxB hlA hxA0 hsh (g 0) (g 1) (g 2)
        (by simpa [h3] using hg) ?_
      fin_cases i
      · exact Or.inl hi
      · exact Or.inr (Or.inl hi)
      · exact Or.inr (Or.inr hi)
      · exact absurd h3 hi
    · refine g2_conic_false r xA xB lA l3 x3 τ lam hlam hxB hlA splitP conicP
        (-(g 0 / g 3)) (-(g 1 / g 3)) (-(g 2 / g 3)) ?_
      ext j
      have := congrFun hg j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
      field_simp
      linear_combination this
  obtain ⟨cx0, cx1, cx2, ξ, hx3⟩ := g2_span4 hb x3
  obtain ⟨cy0, cy1, cy2, η, hy3⟩ := g2_span4 hb y3
  obtain ⟨cm0, cm1, cm2, μ, hm3'⟩ := g2_span4 hb m3
  obtain ⟨Xp, hXd, hXe⟩ := g2_quad_poly cx0 (cx2 * lam) cx1
  obtain ⟨Yp, hYd, hYe⟩ := g2_quad_poly cy0 (cy2 * lam) cy1
  obtain ⟨Mp, hMd, hMe⟩ := g2_quad_poly cm0 (cm2 * lam) cm1
  obtain ⟨mp, hmd, hme⟩ : ∃ p : F[X], p.natDegree ≤ 1 ∧ ∀ s, p.eval s = lam * (P + Q * s) :=
    ⟨C (lam * P) + C (lam * Q) * X,
      natDegree_add_le_of_degree_le (by rw [natDegree_C]; omega)
        ((natDegree_C_mul_le _ _).trans (by rw [natDegree_X])),
      fun s => by simp; ring⟩
  set T := Finset.univ.filter (fun t : Fin 10 => dot xA (r t) ≠ 0) with hTdef
  set Z : Fin 10 → F := fun t => dot l3 (r t) / dot xA (r t) with hZdef
  have hl3 : ∀ t ∈ T, dot l3 (r t) = dot xA (r t) * Z t := by
    intro t ht
    have ha : dot xA (r t) ≠ 0 := (Finset.mem_filter.mp ht).2
    simp only [hZdef]; field_simp
  have ex3 : ∀ t ∈ T, dot x3 (r t) = dot xA (r t) * (Xp.eval (τ t) + ξ * Z t) := by
    intro t ht
    rw [hx3, g2_dot_comb4, hxB, hlA, hl3 t ht, hXe]; ring
  have ey3 : ∀ t ∈ T, dot y3 (r t) = dot xA (r t) * (Yp.eval (τ t) + η * Z t) := by
    intro t ht
    rw [hy3, g2_dot_comb4, hxB, hlA, hl3 t ht, hYe]; ring
  have em3 : ∀ t ∈ T, dot m3 (r t) = dot xA (r t) * (Mp.eval (τ t) + μ * Z t) := by
    intro t ht
    rw [hm3', g2_dot_comb4, hxB, hlA, hl3 t ht, hMe]; ring
  have hPt : ∀ t ∈ T, Z t ^ 2 = lam ^ 2 * τ t ^ 2 * (Xp.eval (τ t) + ξ * Z t) := by
    intro t ht
    have ha : dot xA (r t) ≠ 0 := (Finset.mem_filter.mp ht).2
    have hs := splitP t
    rw [ex3 t ht, hl3 t ht, hlA] at hs
    have : dot xA (r t) ^ 3 * (Z t ^ 2 - lam ^ 2 * τ t ^ 2 * (Xp.eval (τ t) + ξ * Z t)) = 0 := by
      linear_combination hs
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (pow_ne_zero 3 ha))
  have hMt : ∀ t ∈ T, (Mp.eval (τ t) + μ * Z t) ^ 2 =
      mp.eval (τ t) ^ 2 * (Yp.eval (τ t) + η * Z t) := by
    intro t ht
    have ha : dot xA (r t) ≠ 0 := (Finset.mem_filter.mp ht).2
    have hs := splitM t
    rw [em3 t ht, ey3 t ht, hmA] at hs
    rw [hme]
    have : dot xA (r t) ^ 3 * ((Mp.eval (τ t) + μ * Z t) ^ 2 -
        (lam * (P + Q * τ t)) ^ 2 * (Yp.eval (τ t) + η * Z t)) = 0 := by
      linear_combination hs
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (pow_ne_zero 3 ha))
  -- counting
  have hT9 : 9 ≤ T.card := by
    have hc := kill_card (m := 3) (by omega) (by omega) r hgen ![xA, xB, lA]
      (g2_indep_first3 hb) (Finset.univ.filter (fun t : Fin 10 => ¬ dot xA (r t) ≠ 0))
      (fun t ht i => by
        have ha : dot xA (r t) = 0 := by simpa using (Finset.mem_filter.mp ht).2
        fin_cases i <;> simp [hxB, hlA, ha])
    have hsum : T.card + (Finset.univ.filter (fun t : Fin 10 => ¬ dot xA (r t) ≠ 0)).card = 10 := by
      rw [hTdef, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
    omega
  have hfib : ∀ e, (T.filter (fun t => τ t = e)).card ≤ 2 := fun e =>
    kill_card (m := 2) (by omega) (by omega) r hgen ![xB - (e ^ 2) • xA, lA - (lam * e) • xA]
      (g2_indep_shift2 hb _ _) _ (fun t ht i => by
        rw [Finset.mem_filter] at ht
        fin_cases i <;> simp [g2_dot_sub_smul, hxB, hlA, ht.2])
  have hsep : ∀ t ∈ T, ∀ t' ∈ T, τ t = τ t' → Z t = Z t' → t = t' := by
    intro t ht t' ht' hτ hZ
    by_contra hne
    have hc := kill_card (m := 3) (by omega) (by omega) r hgen
      ![xB - (τ t ^ 2) • xA, lA - (lam * τ t) • xA, l3 - Z t • xA]
      (g2_indep_shift3 hb _ _ _) {t, t'} (fun u hu i => by
        rcases Finset.mem_insert.mp hu with rfl | hu
        · fin_cases i <;> (simp [g2_dot_sub_smul, hxB, hlA, hl3 u ht]; try ring)
        · rw [Finset.mem_singleton] at hu
          subst hu
          fin_cases i <;> (simp [g2_dot_sub_smul, hxB, hlA, hl3 u ht', hτ, hZ]; try ring))
    rw [Finset.card_pair hne] at hc
    omega
  have hm0 : mp.eval 0 ≠ 0 := by rw [hme]; simpa using mul_ne_zero hlam hP
  refine g2_cases T τ Z hT9 hfib hsep lam ξ η μ hlam Xp Yp Mp mp hXd hYd hMd hmd hm0 hPt hMt
    ?_ ?_ ?_
  · -- `Z` is a quadratic polynomial in `τ` on four labels
    intro k hk S hS hSZ
    have hw := g2_four_zero four
      (l3 - (k.coeff 0 • xA + k.coeff 2 • xB + (k.coeff 1 / lam) • lA)) S hS (fun t ht => by
        obtain ⟨htT, hZt⟩ := hSZ t ht
        rw [g2_dot_sub_comb3, hxB, hlA, hl3 t htT, hZt, g2_eval_two hk]
        field_simp
        ring)
    exact g2_conic_false r xA xB lA l3 x3 τ lam hlam hxB hlA splitP conicP _ _ _
      (sub_eq_zero.mp hw)
  · -- `x₃, y₃ ∈ span (xA, xB, lA)`
    intro hξ hη
    rw [hξ, zero_smul, add_zero] at hx3
    rw [hη, zero_smul, add_zero] at hy3
    exact g2_indepM_false indepM hx3 hy3
  · -- `m₃ ∈ span (mA, mB)`
    intro hμ k hk hMk
    have hw := g2_four_zero four (m3 - (k.coeff 0 • mA + k.coeff 1 • mB)) T (by omega)
      (fun t ht => by
        rw [g2_dot_sub_comb2, em3 t ht, hMk, eval_mul, hme, g2_eval_one hk, hmB, hmA, hμ]
        ring)
    exact hm3 _ _ (sub_eq_zero.mp hw)

end OctonionRank
