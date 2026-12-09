import OctonionRank.LowerBound.CuspSideParity

/-! The residual wedge is not zero in the singular case.

Split each diagonal section into even and odd
parts, `gᵢ = Evᵢ(X²) + X·Odᵢ(X²)` with `deg Evᵢ ≤ 2`, `deg Odᵢ ≤ 1`, and write
`ℓⱼ² = Mⱼ(X²)`.  If `gᵢ ℓⱼ² = gⱼ ℓᵢ²` identically, then `Ev ∧ M = 0`, `Od ∧ M = 0`, so
`Ev ∧ Od = 0`.  If some `Odₘ ≠ 0`, a nonzero `c` with `∑ cᵢ Odᵢ = 0` (three vectors in a
two-dimensional space) also kills `Ev`, so `∑ cᵢ gᵢ = 0`, contradicting independence.  If all
`Odᵢ = 0`, the `gᵢ` span `⟨1, X², X⁴⟩`, and `1 · X⁴ = (X²)²` is a conic relation, excluded by
`no_conic`. -/

namespace OctonionRank

open Module Polynomial

variable {F : Type*} [Field F]

/-- Even part of a cuspidal section, in the variable `X²`. -/
noncomputable def cuspEv (e : Vec 4 F) : F[X] := C (e 0) + C (e 1) * X + C (e 3) * X ^ 2

/-- Odd part of a cuspidal section, in the variable `X²`. -/
noncomputable def cuspOd (κ : F) (e : Vec 4 F) : F[X] := C (κ * e 0) + C (e 2) * X

theorem cuspPoly_split (κ : F) (e : Vec 4 F) :
    cuspPoly κ e = expand F 2 (cuspEv e) + X * expand F 2 (cuspOd κ e) := by
  simp only [cuspPoly, cuspEv, cuspOd, map_add, map_mul, expand_C, expand_X, map_pow]
  ring

theorem cuspPoly_coeff_two (κ : F) (e : Vec 4 F) : (cuspPoly κ e).coeff 2 = e 1 := by
  simp [cuspPoly, coeff_X_pow, coeff_C_mul, mul_add]

theorem cuspSide_expand_split_zero {A B : F[X]} (h : expand F 2 A + X * expand F 2 B = 0) :
    A = 0 ∧ B = 0 := by
  constructor
  · ext n
    have hn := congrArg (fun p => p.coeff (2 * n)) h
    simp only [coeff_add, coeff_zero] at hn
    rw [coeff_expand (by norm_num), ite_eq_left (dvd_mul_right 2 n),
      Nat.mul_div_cancel_left n (by norm_num)] at hn
    rcases n with _ | n
    · simpa using hn
    · rw [show 2 * (n + 1) = (2 * n + 1) + 1 by ring, coeff_X_mul, coeff_expand (by norm_num),
        ite_eq_right (by omega), add_zero] at hn
      simpa using hn
  · ext n
    have hn := congrArg (fun p => p.coeff (2 * n + 1)) h
    simp only [coeff_add, coeff_zero, coeff_X_mul] at hn
    rw [coeff_expand (by norm_num), ite_eq_right (by omega), coeff_expand (by norm_num),
      ite_eq_left (dvd_mul_right 2 n), Nat.mul_div_cancel_left n (by norm_num), zero_add] at hn
    simpa using hn

variable [CharP F 2] [IsAlgClosed F] {P : RegularPairedData F} {Q : CuspFrame P}
  {s : RegularSide F} {a : Vec 4 F}

namespace CuspSideData

/-- If the splitting wedge vanished identically, the diagonal sections would be pairwise
proportional to the squared polar sections; this is impossible. -/
theorem wedge_ne_zero (S : CuspSideData Q s.x s.y a) (ha : a ≠ 0)
    (hcf : ∀ t, PairIndependent (s.x t) (s.y t) → a ∈ Submodule.span F {s.x t, s.y t})
    (h3 : finrank F s.polarSpan = 3) (hW : ∀ k, cuspWedge S.G S.L k = 0) : False := by
  have h2 := cuspSide_two_poly (F := F)
  -- pairwise proportionality
  have hpair : ∀ i j, S.G i * S.L j ^ 2 = S.G j * S.L i ^ 2 := by
    have e0 := hW 0
    have e1 := hW 1
    have e2 := hW 2
    simp only [cuspWedge, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at e0 e1 e2
    have p12 : S.G 1 * S.L 2 ^ 2 = S.G 2 * S.L 1 ^ 2 := by
      linear_combination e0 - S.G 2 * S.L 1 ^ 2 * h2
    have p20 : S.G 2 * S.L 0 ^ 2 = S.G 0 * S.L 2 ^ 2 := by
      linear_combination e1 - S.G 0 * S.L 2 ^ 2 * h2
    have p01 : S.G 0 * S.L 1 ^ 2 = S.G 1 * S.L 0 ^ 2 := by
      linear_combination e2 - S.G 1 * S.L 0 ^ 2 * h2
    intro i j
    fin_cases i <;> fin_cases j
    exacts [rfl, p01, p20.symm, p01.symm, rfl, p12, p20, p12.symm, rfl]
  set Ev := fun i => cuspEv (S.e i)
  set Od := fun i => cuspOd Q.κ (S.e i)
  set M := fun i => (S.L i).map (frobenius F 2)
  have hG : ∀ i, S.G i = expand F 2 (Ev i) + X * expand F 2 (Od i) := fun i => cuspPoly_split _ _
  have hL : ∀ i, S.L i ^ 2 = expand F 2 (M i) := fun i => cuspSide_sq_expand _
  have hEvOd : ∀ i j, Ev i * M j = Ev j * M i ∧ Od i * M j = Od j * M i := by
    intro i j
    have h := hpair i j
    rw [hG, hG, hL, hL] at h
    have h' : expand F 2 (Ev i * M j - Ev j * M i) + X * expand F 2 (Od i * M j - Od j * M i)
        = 0 := by
      simp only [map_sub, map_mul]
      linear_combination h
    obtain ⟨hA, hB⟩ := cuspSide_expand_split_zero h'
    exact ⟨sub_eq_zero.mp hA, sub_eq_zero.mp hB⟩
  have hL0 : S.L 0 ≠ 0 := by
    intro h0
    have := S.l_indep ha hcf h3 (Pi.single 0 1) (by
      simp [Fin.sum_univ_three, CuspSideData.L] at h0 ⊢
      exact h0)
    have h1 := congrFun this 0
    simp at h1
  have hM0 : M 0 ≠ 0 := by
    intro h0
    apply hL0
    apply Polynomial.map_injective (frobenius F 2) (frobenius_inj F 2)
    rw [Polynomial.map_zero]
    exact h0
  have hEO : ∀ i j, Ev i * Od j = Ev j * Od i := by
    intro i j
    have h : M 0 ^ 2 * (Ev i * Od j - Ev j * Od i) = 0 := by
      linear_combination Od j * M 0 * (hEvOd i 0).1 + Ev 0 * M i * (hEvOd j 0).2 -
        Od i * M 0 * (hEvOd j 0).1 - Ev 0 * M j * (hEvOd i 0).2
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 hM0))
  by_cases hOd : ∃ m, Od m ≠ 0
  · obtain ⟨m, hm⟩ := hOd
    -- three odd parts in a two-dimensional space are dependent
    let H : Submodule F (Vec 3 F) := Submodule.span F
      (Set.range ![fun i => Q.κ * S.e i 0, fun i => S.e i 2])
    have hH : finrank F H < 3 := by
      have := finrank_range_le_card (R := F) (b := ![fun i => Q.κ * S.e i 0, fun i => S.e i 2])
      simp only [Fintype.card_fin] at this
      change finrank F H ≤ 2 at this
      omega
    obtain ⟨c, hc, hperp⟩ := exists_dot_orthogonal_vec H hH
    have hc0 := hperp _ (Submodule.subset_span ⟨0, rfl⟩)
    have hc1 := hperp _ (Submodule.subset_span ⟨1, rfl⟩)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, dot,
      Fin.sum_univ_three] at hc0 hc1
    have hOdc : ∑ i, C (c i) * Od i = 0 := by
      simp only [Fin.sum_univ_three, Od, cuspOd, C_mul]
      have e0 : C (c 0 * (Q.κ * S.e 0 0) + c 1 * (Q.κ * S.e 1 0) + c 2 * (Q.κ * S.e 2 0)) =
        (0 : F[X]) := by rw [hc0, C_0]
      have e1 : C (c 0 * S.e 0 2 + c 1 * S.e 1 2 + c 2 * S.e 2 2) = (0 : F[X]) := by
        rw [hc1, C_0]
      simp only [C_add, C_mul] at e0 e1
      linear_combination e0 + X * e1
    have hEvc : ∑ i, C (c i) * Ev i = 0 := by
      have : (∑ i, C (c i) * Ev i) * Od m = 0 := by
        calc (∑ i, C (c i) * Ev i) * Od m = Ev m * ∑ i, C (c i) * Od i := by
              rw [Finset.sum_mul, Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc, hEO i m]; ring
          _ = 0 := by rw [hOdc, mul_zero]
      exact (mul_eq_zero.mp this).resolve_right hm
    apply hc
    apply S.g_indep c
    have : ∑ i, C (c i) * S.G i =
        expand F 2 (∑ i, C (c i) * Ev i) + X * expand F 2 (∑ i, C (c i) * Od i) := by
      simp only [hG, map_sum, map_mul, expand_C, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hEvc, hOdc, map_zero, mul_zero, add_zero] at this
    exact this
  · push Not at hOd
    -- the diagonal sections span ⟨1, X², X⁴⟩
    have hGe : ∀ i, S.G i = expand F 2 (Ev i) := fun i => by rw [hG, hOd i, map_zero, mul_zero,
      add_zero]
    let V : Submodule F F[X] := Submodule.span F (Set.range ![(1 : F[X]), X ^ 2, X ^ 4])
    have hGV : ∀ i, S.G i ∈ V := by
      intro i
      have : S.G i = S.e i 0 • (1 : F[X]) + S.e i 1 • X ^ 2 + S.e i 3 • X ^ 4 := by
        rw [hGe]
        simp only [Ev, cuspEv, map_add, map_mul, map_pow, expand_C, expand_X, smul_eq_C_mul]
        ring
      rw [this]
      refine add_mem (add_mem ?_ ?_) ?_ <;> refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
    have hli : LinearIndependent F S.G := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have := S.g_indep c (by simpa [smul_eq_C_mul, CuspSideData.G] using hc)
      rw [this]; rfl
    have : FiniteDimensional F V := FiniteDimensional.span_of_finite F (Set.finite_range _)
    have hle : Submodule.span F (Set.range S.G) ≤ V := Submodule.span_le.mpr (by
      rintro _ ⟨i, rfl⟩; exact hGV i)
    have hEq : Submodule.span F (Set.range S.G) = V := by
      apply Submodule.eq_of_le_of_finrank_le hle
      rw [finrank_span_eq_card hli]
      have := finrank_range_le_card (R := F) (b := ![(1 : F[X]), X ^ 2, X ^ 4])
      rw [Fintype.card_fin] at this
      exact this
    have hmem : ∀ q : F[X], q ∈ V → ∃ c : Fin 3 → F, ∑ i, C (c i) * S.G i = q := by
      intro q hq
      rw [← hEq, Submodule.mem_span_range_iff_exists_fun] at hq
      obtain ⟨c, hc⟩ := hq
      exact ⟨c, by simpa [smul_eq_C_mul] using hc⟩
    obtain ⟨p, hp⟩ := hmem 1 (Submodule.subset_span ⟨0, rfl⟩)
    obtain ⟨q, hq⟩ := hmem (X ^ 2) (Submodule.subset_span ⟨1, rfl⟩)
    obtain ⟨r, hr⟩ := hmem (X ^ 4) (Submodule.subset_span ⟨2, rfl⟩)
    have hconic := S.no_conic (fun i j => p i * r j - q i * q j) (by
      have : ∑ i, ∑ j, C (p i * r j - q i * q j) * cuspPoly Q.κ (S.e i) * cuspPoly Q.κ (S.e j) =
          (∑ i, C (p i) * S.G i) * (∑ j, C (r j) * S.G j) -
            (∑ i, C (q i) * S.G i) * (∑ j, C (q j) * S.G j) := by
        simp only [Fin.sum_univ_three, C_sub, C_mul, CuspSideData.G]
        ring
      rw [this, hp, hq, hr]
      ring) (fun i => S.e i 1)
    have hp2 : ∑ i, p i * S.e i 1 = 0 := by
      have := congrArg (fun f => f.coeff 2) hp
      simpa [finsetSum_coeff, coeff_C_mul, CuspSideData.G, cuspPoly_coeff_two, coeff_one]
        using this
    have hq2 : ∑ i, q i * S.e i 1 = 1 := by
      have := congrArg (fun f => f.coeff 2) hq
      simpa [finsetSum_coeff, coeff_C_mul, CuspSideData.G, cuspPoly_coeff_two] using this
    have : ∑ i, ∑ j, (p i * r j - q i * q j) * S.e i 1 * S.e j 1 =
        (∑ i, p i * S.e i 1) * (∑ j, r j * S.e j 1) -
          (∑ i, q i * S.e i 1) * (∑ j, q j * S.e j 1) := by
      simp only [Fin.sum_univ_three]; ring
    rw [this, hp2, hq2] at hconic
    simp at hconic

end CuspSideData

end OctonionRank
