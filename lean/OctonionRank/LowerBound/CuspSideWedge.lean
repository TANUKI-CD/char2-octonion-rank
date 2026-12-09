import OctonionRank.LowerBound.CuspSidePolar

/-! The splitting wedge of raw cuspidal side data: the equation `g(rᵢ) ∧ ℓ(rᵢ)^[2] = 0`
and the division by `P`.

`cuspWedge G L` is the cross product `G × L^[2]` (signs are irrelevant in characteristic
two).  It vanishes at the ten parameters, hence equals `P · R` with
`P = ∏ₜ (X - τₜ)` and `deg R ≤ 2`.  Its contractions with `L^[2]` and with `G` vanish
identically, so `∑ Lₖ² Rₖ = 0` and `∑ Gₖ Rₖ = 0`. -/

namespace OctonionRank

open Module Polynomial

variable {F : Type*} [Field F]

/-- The cross product `G × L^[2]` in characteristic two. -/
noncomputable def cuspWedge (G L : Fin 3 → F[X]) : Fin 3 → F[X] :=
  ![G 1 * L 2 ^ 2 + G 2 * L 1 ^ 2, G 2 * L 0 ^ 2 + G 0 * L 2 ^ 2, G 0 * L 1 ^ 2 + G 1 * L 0 ^ 2]

theorem cuspSide_two_poly [CharP F 2] : (2 : F[X]) = 0 := by
  rw [← C_ofNat, cuspSide_two, C_0]

theorem cuspWedge_contract_L [CharP F 2] (G L : Fin 3 → F[X]) :
    ∑ k, L k ^ 2 * cuspWedge G L k = 0 := by
  simp only [Fin.sum_univ_three, cuspWedge, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  linear_combination (G 0 * L 1 ^ 2 * L 2 ^ 2 + G 1 * L 0 ^ 2 * L 2 ^ 2 +
    G 2 * L 0 ^ 2 * L 1 ^ 2) * cuspSide_two_poly (F := F)

theorem cuspWedge_contract_G [CharP F 2] (G L : Fin 3 → F[X]) :
    ∑ k, G k * cuspWedge G L k = 0 := by
  simp only [Fin.sum_univ_three, cuspWedge, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  linear_combination (G 0 * G 1 * L 2 ^ 2 + G 0 * G 2 * L 1 ^ 2 +
    G 1 * G 2 * L 0 ^ 2) * cuspSide_two_poly (F := F)

/-- Pointwise splitting: a rank-one symmetric projected dyad `u vᵀ = λ² g gᵀ` with polar
vector `λ² l^[2]` has `g ∧ l^[2] = 0`. -/
theorem cuspSide_point_wedge [CharP F 2] {u v g l : Fin 3 → F} {p q lam : F} (hlam : lam ≠ 0)
    (h1 : ∀ i j, u i * v j = lam ^ 2 * (g i * g j))
    (h2 : ∀ i, u i * q + p * v i = lam ^ 2 * l i ^ 2) (i j : Fin 3) :
    g i * l j ^ 2 + g j * l i ^ 2 = 0 := by
  have htwo := cuspSide_two (F := F)
  by_cases hg : ∀ m, g m = 0
  · rw [hg i, hg j]; ring
  push Not at hg
  obtain ⟨m, hm⟩ := hg
  have hl2 : lam ^ 2 * g m ≠ 0 := mul_ne_zero (pow_ne_zero 2 hlam) hm
  have hA : g i * u j = g j * u i := by
    have : lam ^ 2 * g m * (g i * u j - g j * u i) = 0 := by
      linear_combination u i * h1 j m - u j * h1 i m
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hl2)
  have hB : g i * v j = g j * v i := by
    have : lam ^ 2 * g m * (g i * v j - g j * v i) = 0 := by
      linear_combination v i * h1 m j - v j * h1 m i
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hl2)
  have : lam ^ 2 * (g i * l j ^ 2 + g j * l i ^ 2) = 0 := by
    linear_combination -(g i) * h2 j - g j * h2 i + q * hA + p * hB +
      (q * g j * u i + p * g j * v i) * htwo
  exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hlam)

/-- The polynomial `P = ∏ₜ (X - τₜ)` of the ten parameters. -/
noncomputable def cuspP [CharP F 2] [IsAlgClosed F] {P : RegularPairedData F} (Q : CuspFrame P) :
    F[X] := ∏ t, (X - C (Q.τ t))

section

variable [CharP F 2] [IsAlgClosed F] {P : RegularPairedData F} (Q : CuspFrame P)

theorem cuspP_monic : (cuspP Q).Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

theorem cuspP_natDegree : (cuspP Q).natDegree = 10 := by
  rw [cuspP, natDegree_prod_of_monic _ _ fun t _ => monic_X_sub_C _]
  simp

theorem cuspP_ne_zero : cuspP Q ≠ 0 := (cuspP_monic Q).ne_zero

theorem cuspP_coeff_zero_ne : (cuspP Q).coeff 0 ≠ 0 := by
  rw [coeff_zero_eq_eval_zero, cuspP, eval_prod]
  rw [Finset.prod_ne_zero_iff]
  intro t _
  simpa using Q.ne t

theorem cuspP_dvd {p : F[X]} (hp : ∀ t, p.eval (Q.τ t) = 0) : cuspP Q ∣ p := by
  apply Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C Q.inj)
  intro t
  exact dvd_iff_isRoot.mpr (hp t)

theorem cuspP_quot {p : F[X]} (hdeg : p.natDegree ≤ 12) (hp : ∀ t, p.eval (Q.τ t) = 0) :
    ∃ R : F[X], p = cuspP Q * R ∧ R.natDegree ≤ 2 := by
  obtain ⟨R, hR⟩ := cuspP_dvd Q hp
  refine ⟨R, hR, ?_⟩
  by_cases h0 : R = 0
  · rw [h0]; simp
  have := natDegree_mul (cuspP_ne_zero Q) h0
  rw [← hR, cuspP_natDegree] at this
  omega

end

namespace CuspSideData

variable [CharP F 2] [IsAlgClosed F] {P : RegularPairedData F} {Q : CuspFrame P}
  {x y : Fin 10 → Vec 4 F} {a : Vec 4 F}

/-- The diagonal sections. -/
noncomputable def G (S : CuspSideData Q x y a) (i : Fin 3) : F[X] := cuspPoly Q.κ (S.e i)

/-- The polar sections. -/
noncomputable def L (S : CuspSideData Q x y a) (i : Fin 3) : F[X] := cuspPoly Q.κ (S.d i)

theorem wedge_eval_pair (S : CuspSideData Q x y a) (t : Fin 10) (i j : Fin 3) :
    (S.G i).eval (Q.τ t) * (S.L j).eval (Q.τ t) ^ 2 +
      (S.G j).eval (Q.τ t) * (S.L i).eval (Q.τ t) ^ 2 = 0 :=
  cuspSide_point_wedge (u := fun i => dot (S.ξ i) (x t)) (v := fun i => dot (S.ξ i) (y t))
    (p := dot S.χ (x t)) (q := dot S.χ (y t)) (Q.lam_ne_zero t)
    (fun i j => S.gram t i j) (fun i => S.polar t i) i j

theorem wedge_eval (S : CuspSideData Q x y a) (t : Fin 10) (k : Fin 3) :
    (cuspWedge S.G S.L k).eval (Q.τ t) = 0 := by
  fin_cases k <;> simp only [cuspWedge, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, eval_add, eval_mul, eval_pow]
  · exact S.wedge_eval_pair t 1 2
  · exact S.wedge_eval_pair t 2 0
  · exact S.wedge_eval_pair t 0 1

theorem G_natDegree (S : CuspSideData Q x y a) (i : Fin 3) : (S.G i).natDegree ≤ 4 :=
  cuspPoly_natDegree _ _

theorem L_natDegree (S : CuspSideData Q x y a) (i : Fin 3) : (S.L i).natDegree ≤ 4 :=
  cuspPoly_natDegree _ _

theorem wedge_natDegree (S : CuspSideData Q x y a) (k : Fin 3) :
    (cuspWedge S.G S.L k).natDegree ≤ 12 := by
  have hterm : ∀ i j, (S.G i * S.L j ^ 2).natDegree ≤ 12 := fun i j =>
    natDegree_mul_le_of_le (S.G_natDegree i) (natDegree_pow_le_of_le 2 (S.L_natDegree j))
  fin_cases k <;> simp only [cuspWedge, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] <;> exact natDegree_add_le_of_degree_le (hterm _ _) (hterm _ _)

/-- The residual of the wedge after division by `P`. -/
theorem exists_residual (S : CuspSideData Q x y a) :
    ∃ R : Fin 3 → F[X], (∀ k, cuspWedge S.G S.L k = cuspP Q * R k) ∧ ∀ k, (R k).natDegree ≤ 2 := by
  choose R hR hdeg using fun k => cuspP_quot Q (S.wedge_natDegree k) (fun t => S.wedge_eval t k)
  exact ⟨R, hR, hdeg⟩

theorem residual_contract_L (S : CuspSideData Q x y a) {R : Fin 3 → F[X]}
    (hR : ∀ k, cuspWedge S.G S.L k = cuspP Q * R k) : ∑ k, S.L k ^ 2 * R k = 0 := by
  have h := cuspWedge_contract_L S.G S.L
  simp only [hR] at h
  have : cuspP Q * ∑ k, S.L k ^ 2 * R k = 0 := by
    rw [← h, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  exact (mul_eq_zero.mp this).resolve_left (cuspP_ne_zero Q)

theorem residual_contract_G (S : CuspSideData Q x y a) {R : Fin 3 → F[X]}
    (hR : ∀ k, cuspWedge S.G S.L k = cuspP Q * R k) : ∑ k, S.G k * R k = 0 := by
  have h := cuspWedge_contract_G S.G S.L
  simp only [hR] at h
  have : cuspP Q * ∑ k, S.G k * R k = 0 := by
    rw [← h, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  exact (mul_eq_zero.mp this).resolve_left (cuspP_ne_zero Q)

end CuspSideData

end OctonionRank
