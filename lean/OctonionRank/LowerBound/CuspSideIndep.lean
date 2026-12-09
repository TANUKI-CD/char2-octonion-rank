import OctonionRank.LowerBound.CuspSideData

/-! Independence facts for raw cuspidal side data: the three diagonal sections `gᵢ` are
independent, the three polar sections `ℓᵢ` are independent, and the projected dyads
`g(rₜ) g(rₜ)ᵀ` satisfy no conic relation. -/

namespace OctonionRank

open Module Polynomial

variable {F : Type*} [Field F] [CharP F 2] [IsAlgClosed F] {P : RegularPairedData F}
  {Q : CuspFrame P} {s : RegularSide F} {a : Vec 4 F}

namespace CuspSideData

/-- Projected alternating forms are onto the alternating `3 × 3` forms: a coefficient
matrix killing all of them is alternating. -/
theorem alt_coeff (S : CuspSideData Q s.x s.y a) (D : Fin 3 → Fin 3 → F)
    (hD : ∀ v, ∑ i, ∑ j, D i j * bil (s.A v) (S.ξ i) (S.ξ j) = 0) (k l : Fin 3) :
    D k l + D l k = 0 := by
  choose z hz using fun m => cuspSide_exists_dual S.indep (Pi.single m 1)
  obtain ⟨v, hv⟩ := s.onto _ (wedge_isAlt (z k) (z l))
  have h := hD v
  rw [hv] at h
  simp only [bil_wedge, dot_comm_vec (z l), dot_comm_vec (z k), hz, Pi.single_apply,
    mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero] at h
  simp at h
  linear_combination h

/-- The pairing of the alternating form with two basis covectors is the label sum. -/
theorem bil_gram (S : CuspSideData Q s.x s.y a) (v : Vec 6 F) (i j : Fin 3) :
    bil (s.A v) (S.ξ i) (S.ξ j) = ∑ t, dot (s.α t) v * (Q.lam t ^ 2 *
      ((cuspPoly Q.κ (S.e i)).eval (Q.τ t) * (cuspPoly Q.κ (S.e j)).eval (Q.τ t))) := by
  rw [s.bil_A]
  exact Finset.sum_congr rfl fun t _ => by rw [S.gram]

/-- A coefficient combination of the projected forms is a label sum. -/
theorem bil_coeff_sum (S : CuspSideData Q s.x s.y a) (D : Fin 3 → Fin 3 → F) (v : Vec 6 F) :
    ∑ i, ∑ j, D i j * bil (s.A v) (S.ξ i) (S.ξ j) = ∑ t, dot (s.α t) v * Q.lam t ^ 2 *
      ∑ i, ∑ j, D i j * ((cuspPoly Q.κ (S.e i)).eval (Q.τ t) *
        (cuspPoly Q.κ (S.e j)).eval (Q.τ t)) := by
  calc ∑ i, ∑ j, D i j * bil (s.A v) (S.ξ i) (S.ξ j)
      = ∑ i, ∑ j, ∑ t, dot (s.α t) v * Q.lam t ^ 2 * (D i j *
          ((cuspPoly Q.κ (S.e i)).eval (Q.τ t) * (cuspPoly Q.κ (S.e j)).eval (Q.τ t))) := by
        simp only [bil_gram, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ i, ∑ t, ∑ j, dot (s.α t) v * Q.lam t ^ 2 * (D i j *
          ((cuspPoly Q.κ (S.e i)).eval (Q.τ t) * (cuspPoly Q.κ (S.e j)).eval (Q.τ t))) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]

omit [CharP F 2] [IsAlgClosed F] in
theorem eval_sum_C_mul (c : Fin 3 → F) (G : Fin 3 → F[X]) (τ : F) :
    (∑ i, C (c i) * G i).eval τ = ∑ i, c i * (G i).eval τ := by
  simp [Polynomial.eval_finsetSum]

/-- The diagonal sections are independent. -/
theorem g_indep (S : CuspSideData Q s.x s.y a) (c : Fin 3 → F)
    (hc : ∑ i, C (c i) * cuspPoly Q.κ (S.e i) = 0) : c = 0 := by
  have hev : ∀ t, ∑ i, c i * (cuspPoly Q.κ (S.e i)).eval (Q.τ t) = 0 := by
    intro t
    rw [← eval_sum_C_mul, hc, Polynomial.eval_zero]
  funext l
  have h := S.alt_coeff (fun i j => c i * if j = l + 1 then 1 else 0) (by
    intro v
    rw [bil_coeff_sum]
    apply Finset.sum_eq_zero; intro t _
    have hz : ∑ i, ∑ j, (c i * if j = l + 1 then (1 : F) else 0) *
        ((cuspPoly Q.κ (S.e i)).eval (Q.τ t) * (cuspPoly Q.κ (S.e j)).eval (Q.τ t)) =
        (∑ i, c i * (cuspPoly Q.κ (S.e i)).eval (Q.τ t)) *
          (cuspPoly Q.κ (S.e (l + 1))).eval (Q.τ t) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single (l + 1)]
      · simp only [ite_true]; ring
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hz, hev t, zero_mul, mul_zero]) l (l + 1)
  have hne : l + 1 ≠ l := by fin_cases l <;> decide
  simpa [hne] using h

/-- No conic relation among the diagonal sections: a quadratic relation has zero
quadratic form. -/
theorem no_conic (S : CuspSideData Q s.x s.y a) (D : Fin 3 → Fin 3 → F)
    (hD : ∑ i, ∑ j, C (D i j) * cuspPoly Q.κ (S.e i) * cuspPoly Q.κ (S.e j) = 0)
    (u : Fin 3 → F) : ∑ i, ∑ j, D i j * u i * u j = 0 := by
  have h2 := cuspSide_two (F := F)
  set G := fun i => cuspPoly Q.κ (S.e i) with hG
  have hev : ∀ t, ∑ i, ∑ j, D i j * ((G i).eval (Q.τ t) * (G j).eval (Q.τ t)) = 0 := by
    intro t
    have := congrArg (Polynomial.eval (Q.τ t)) hD
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_zero] at this
    rw [← this]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hoff : ∀ k l, D k l + D l k = 0 := S.alt_coeff D (by
    intro v
    rw [bil_coeff_sum]
    exact Finset.sum_eq_zero fun t _ => by rw [hev t, mul_zero])
  -- the diagonal coefficients vanish
  choose w hw using fun i => IsAlgClosed.exists_pow_nat_eq (D i i) (by norm_num : 0 < 2)
  have hsq : (∑ i, C (w i) * G i) ^ 2 = 0 := by
    rw [← hD]
    simp only [Fin.sum_univ_three, ← hw, C_pow]
    have e01 : C (D 0 1) + C (D 1 0) = 0 := by rw [← C_add, hoff 0 1, C_0]
    have e02 : C (D 0 2) + C (D 2 0) = 0 := by rw [← C_add, hoff 0 2, C_0]
    have e12 : C (D 1 2) + C (D 2 1) = 0 := by rw [← C_add, hoff 1 2, C_0]
    have hC2 : (2 : F[X]) = 0 := by rw [← C_ofNat, h2, C_0]
    linear_combination (C (w 0) * G 0 * (C (w 1) * G 1) + C (w 0) * G 0 * (C (w 2) * G 2) +
          C (w 1) * G 1 * (C (w 2) * G 2)) * hC2 -
      G 0 * G 1 * e01 - G 0 * G 2 * e02 - G 1 * G 2 * e12
  have hw0 := S.g_indep w (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hsq)
  have hdiag : ∀ i, D i i = 0 := fun i => by rw [← hw i, hw0]; simp
  simp only [Fin.sum_univ_three, hdiag]
  have e01 := hoff 0 1
  have e02 := hoff 0 2
  have e12 := hoff 1 2
  linear_combination u 0 * u 1 * e01 + u 0 * u 2 * e02 + u 1 * u 2 * e12

end CuspSideData

end OctonionRank
