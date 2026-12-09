import OctonionRank.LowerBound.CuspSideNonzero

/-! The basis change of the cusp section, to quotient coordinates in which the
residual is `γ (X², 1, 0)`.

The residual is `R = r₀ + X² r₂` with `r₀, r₂` independent.  Taking the new basis
`ξ₀' = ∑ r₂ₖ ξₖ`, `ξ₁' = ∑ r₀ₖ ξₖ`, and a completing covector, the contractions give
`g₁ = X² g₀` and `ℓ₁ = X ℓ₀`.  In the new basis the residual has the form `(X² ρ, ρ, 0)` with
`deg (X² ρ) ≤ 2`, so `ρ = γ` is a nonzero constant and `g₂ ℓ₀² + g₀ ℓ₂² = γ P`. -/

namespace OctonionRank

open Module Polynomial

variable {F : Type*} [Field F]

theorem cuspSide_li_rotate {u v w : Fin 3 → F} (h : LinearIndependent F ![w, u, v]) :
    LinearIndependent F ![u, v, w] := by
  rw [Fintype.linearIndependent_iff] at h ⊢
  intro g hg i
  have h' := h ![g 2, g 0, g 1] (by
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hg ⊢
    rw [← hg]; abel)
  fin_cases i
  exacts [h' 1, h' 2, h' 0]

/-- Two independent vectors of `F³` extend to a basis by a standard vector. -/
theorem cuspSide_exists_completion {u v : Fin 3 → F} (h : LinearIndependent F ![u, v]) :
    ∃ j : Fin 3, LinearIndependent F ![u, v, Pi.single j 1] := by
  by_contra hall
  push Not at hall
  have hmem : ∀ j : Fin 3, (Pi.single j 1 : Fin 3 → F) ∈ Submodule.span F (Set.range ![u, v]) := by
    intro j
    by_contra hj
    apply hall j
    apply cuspSide_li_rotate
    exact linearIndependent_finCons.mpr ⟨h, hj⟩
  have htop : Submodule.span F (Set.range ![u, v]) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro z
    have : z = ∑ j, z j • (Pi.single j 1 : Fin 3 → F) := by
      funext k; simp [Finset.sum_apply, Pi.single_apply]
    rw [this]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hmem j)
  have h1 := finrank_range_le_card (R := F) (b := ![u, v])
  change finrank F (Submodule.span F (Set.range ![u, v])) ≤ Fintype.card (Fin 2) at h1
  rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card] at h1
  simp at h1

variable [CharP F 2] [IsAlgClosed F] {P : RegularPairedData F} {Q : CuspFrame P}
  {s : RegularSide F} {a : Vec 4 F} {x y : Fin 10 → Vec 4 F}

namespace CuspSideData

theorem change_G (S : CuspSideData Q x y a) (M N : Fin 3 → Fin 3 → F)
    (hN : ∀ i k, N i k ^ 2 = M i k) (hM : LinearIndependent F M) (i : Fin 3) :
    (S.change M N hN hM).G i = ∑ k, C (M i k) * S.G k := by
  simp only [CuspSideData.G, change_e, cuspPoly_sum]

theorem change_L_sq (S : CuspSideData Q x y a) (M N : Fin 3 → Fin 3 → F)
    (hN : ∀ i k, N i k ^ 2 = M i k) (hM : LinearIndependent F M) (i : Fin 3) :
    (S.change M N hN hM).L i ^ 2 = ∑ k, C (M i k) * S.L k ^ 2 := by
  simp only [CuspSideData.L, change_d]
  rw [cuspPoly_sum]
  simp only [Fin.sum_univ_three, ← hN, C_pow]
  linear_combination (C (N i 0) * cuspPoly Q.κ (S.d 0) * (C (N i 1) * cuspPoly Q.κ (S.d 1)) +
    C (N i 0) * cuspPoly Q.κ (S.d 0) * (C (N i 2) * cuspPoly Q.κ (S.d 2)) +
    C (N i 1) * cuspPoly Q.κ (S.d 1) * (C (N i 2) * cuspPoly Q.κ (S.d 2))) *
      cuspSide_two_poly (F := F)

/-- A vanishing combination of squared polar sections has zero coefficients. -/
theorem sq_comb_zero (S : CuspSideData Q s.x s.y a) (ha : a ≠ 0)
    (hcf : ∀ t, PairIndependent (s.x t) (s.y t) → a ∈ Submodule.span F {s.x t, s.y t})
    (h3 : finrank F s.polarSpan = 3) (r : Fin 3 → F) (h : ∑ k, C (r k) * S.L k ^ 2 = 0) :
    r = 0 := by
  choose w hw using fun k => IsAlgClosed.exists_pow_nat_eq (r k) (by norm_num : 0 < 2)
  have hsq : (∑ k, C (w k) * S.L k) ^ 2 = 0 := by
    rw [← h]
    simp only [Fin.sum_univ_three, ← hw, C_pow]
    linear_combination (C (w 0) * S.L 0 * (C (w 1) * S.L 1) + C (w 0) * S.L 0 * (C (w 2) * S.L 2) +
      C (w 1) * S.L 1 * (C (w 2) * S.L 2)) * cuspSide_two_poly (F := F)
  have hw0 := S.l_indep ha hcf h3 w (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hsq)
  funext k
  rw [← hw k, hw0]
  simp

/-- The normalized basis: `g₁ = X² g₀`, `ℓ₁ = X ℓ₀`, and `g₂ ℓ₀² + g₀ ℓ₂² = γ P`, `γ ≠ 0`. -/
theorem exists_normal (S : CuspSideData Q s.x s.y a) (ha : a ≠ 0)
    (hcf : ∀ t, PairIndependent (s.x t) (s.y t) → a ∈ Submodule.span F {s.x t, s.y t})
    (h3 : finrank F s.polarSpan = 3) :
    ∃ S' : CuspSideData Q s.x s.y a, S'.G 1 = X ^ 2 * S'.G 0 ∧ S'.L 1 = X * S'.L 0 ∧
      ∃ γ : F, γ ≠ 0 ∧ S'.G 2 * S'.L 0 ^ 2 + S'.G 0 * S'.L 2 ^ 2 = cuspP Q * C γ := by
  have h2 := cuspSide_two_poly (F := F)
  obtain ⟨R, hR, hdeg⟩ := S.exists_residual
  have h1 := S.residual_coeff_one ha hcf h3 hR hdeg
  set r0 : Fin 3 → F := fun k => (R k).coeff 0 with hr0
  set r2 : Fin 3 → F := fun k => (R k).coeff 2 with hr2
  have hRf : ∀ k, R k = C (r0 k) + C (r2 k) * X ^ 2 := by
    intro k
    have := cuspSide_quad_form (hdeg k)
    rw [h1 k, C_0, zero_mul, add_zero] at this
    exact this
  have hGsum : ∑ k, C (r0 k) * S.G k + X ^ 2 * ∑ k, C (r2 k) * S.G k = 0 := by
    have := S.residual_contract_G hR
    simp only [Fin.sum_univ_three, hRf] at this ⊢
    linear_combination this
  have hLsum : ∑ k, C (r0 k) * S.L k ^ 2 + X ^ 2 * ∑ k, C (r2 k) * S.L k ^ 2 = 0 := by
    have := S.residual_contract_L hR
    simp only [Fin.sum_univ_three, hRf] at this ⊢
    linear_combination this
  -- the residual is nonzero
  have hRne : ¬ ∀ k, R k = 0 := by
    intro hz
    apply S.wedge_ne_zero ha hcf h3
    intro k
    rw [hR k, hz k, mul_zero]
  -- independence of the two coefficient vectors
  have hli : LinearIndependent F ![r2, r0] := by
    by_contra hne
    rw [Fintype.not_linearIndependent_iff] at hne
    obtain ⟨g, hg, i, hi⟩ := hne
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
    have hk : ∀ k, g 0 * r2 k + g 1 * r0 k = 0 := fun k => by
      have := congrFun hg k
      simpa using this
    set A2 := ∑ k, C (r2 k) * S.L k ^ 2
    set A0 := ∑ k, C (r0 k) * S.L k ^ 2
    have e1 : C (g 0) * A2 + C (g 1) * A0 = 0 := by
      have : ∀ k, C (g 0) * C (r2 k) + C (g 1) * C (r0 k) = 0 := fun k => by
        rw [← C_mul, ← C_mul, ← C_add, hk k, C_0]
      simp only [A2, A0, Fin.sum_univ_three]
      linear_combination S.L 0 ^ 2 * this 0 + S.L 1 ^ 2 * this 1 + S.L 2 ^ 2 * this 2
    have e2 : (C (g 0) + C (g 1) * X ^ 2) * A2 = 0 := by
      linear_combination e1 + C (g 1) * hLsum - C (g 1) * A0 * h2
    have hne0 : C (g 0) + C (g 1) * X ^ 2 ≠ 0 := by
      intro h
      have c0 : g 0 = 0 := by
        have := congrArg (fun p => p.coeff 0) h
        simpa [coeff_X_pow] using this
      have c2 : g 1 = 0 := by
        have := congrArg (fun p => p.coeff 2) h
        simpa [coeff_X_pow, coeff_C] using this
      fin_cases i
      exacts [hi c0, hi c2]
    have hA2 : A2 = 0 := (mul_eq_zero.mp e2).resolve_left hne0
    have hA0 : A0 = 0 := by
      have : A0 + X ^ 2 * A2 = 0 := hLsum
      rw [hA2, mul_zero, add_zero] at this
      exact this
    have hr2z := S.sq_comb_zero ha hcf h3 r2 hA2
    have hr0z := S.sq_comb_zero ha hcf h3 r0 hA0
    apply hRne
    intro k
    rw [hRf k, show r0 k = 0 from congrFun hr0z k, show r2 k = 0 from congrFun hr2z k]
    simp
  obtain ⟨j, hj⟩ := cuspSide_exists_completion hli
  set M : Fin 3 → Fin 3 → F := ![r2, r0, Pi.single j 1] with hMdef
  choose N hN using fun i k => IsAlgClosed.exists_pow_nat_eq (M i k) (by norm_num : 0 < 2)
  set S' := S.change M N hN hj with hS'
  have hG0 : S'.G 0 = ∑ k, C (r2 k) * S.G k := S.change_G M N hN hj 0
  have hG1' : S'.G 1 = ∑ k, C (r0 k) * S.G k := S.change_G M N hN hj 1
  have hL0 : S'.L 0 ^ 2 = ∑ k, C (r2 k) * S.L k ^ 2 := S.change_L_sq M N hN hj 0
  have hL1' : S'.L 1 ^ 2 = ∑ k, C (r0 k) * S.L k ^ 2 := S.change_L_sq M N hN hj 1
  have hG1 : S'.G 1 = X ^ 2 * S'.G 0 := by
    rw [hG0, hG1']
    linear_combination hGsum - X ^ 2 * (∑ k, C (r2 k) * S.G k) * h2
  have hL1 : S'.L 1 = X * S'.L 0 := by
    have E : S'.L 1 ^ 2 + X ^ 2 * S'.L 0 ^ 2 = 0 := by rw [hL0, hL1']; exact hLsum
    have hsq : (S'.L 1 - X * S'.L 0) ^ 2 = 0 := by
      linear_combination E - S'.L 1 * (X * S'.L 0) * h2
    exact sub_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hsq)
  refine ⟨S', hG1, hL1, ?_⟩
  obtain ⟨R', hR', hdeg'⟩ := S'.exists_residual
  have hW2 : cuspWedge S'.G S'.L 2 = 0 := by
    simp only [cuspWedge, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [hG1, hL1]
    linear_combination S'.G 0 * X ^ 2 * S'.L 0 ^ 2 * h2
  have hW0 : cuspWedge S'.G S'.L 0 = X ^ 2 * cuspWedge S'.G S'.L 1 := by
    simp only [cuspWedge, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hG1, hL1]
    ring
  have hR2 : R' 2 = 0 := by
    have := hR' 2
    rw [hW2] at this
    exact (mul_eq_zero.mp this.symm).resolve_left (cuspP_ne_zero Q)
  have hR0 : R' 0 = X ^ 2 * R' 1 := by
    have h0 := hR' 0
    rw [hW0, hR' 1] at h0
    have : cuspP Q * (R' 0 - X ^ 2 * R' 1) = 0 := by linear_combination -h0
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (cuspP_ne_zero Q))
  have hR1ne : R' 1 ≠ 0 := by
    intro hz
    apply S'.wedge_ne_zero ha hcf h3
    have e0 : cuspWedge S'.G S'.L 0 = 0 := by rw [hR' 0, hR0, hz]; simp
    have e1 : cuspWedge S'.G S'.L 1 = 0 := by rw [hR' 1, hz]; simp
    intro k
    fin_cases k
    exacts [e0, e1, hW2]
  have hdeg1 : (R' 1).natDegree = 0 := by
    have hd := hdeg' 0
    rw [hR0, natDegree_mul (pow_ne_zero 2 X_ne_zero) hR1ne, natDegree_X_pow] at hd
    omega
  refine ⟨(R' 1).coeff 0, ?_, ?_⟩
  · intro hγ
    apply hR1ne
    rw [eq_C_of_natDegree_eq_zero hdeg1, hγ, C_0]
  · have := hR' 1
    simp only [cuspWedge, Matrix.cons_val_one, Matrix.cons_val_zero] at this
    rw [this, ← eq_C_of_natDegree_eq_zero hdeg1]

end CuspSideData

end OctonionRank
