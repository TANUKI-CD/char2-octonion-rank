import OctonionRank.LowerBound.RegularTenFlatCuspSideForm

/-! First step of the terminal argument: the two common quotient coordinates.  The plus pair
`ξ₀, ξ₁` and the minus pair `η₀, η₁` of cuspidal side forms give the same alternating
functional up to Hodge duality, hence `ξᵢ · ηⱼ = 0` for `i, j ∈ {0, 1}`. -/

namespace OctonionRank

open Module Polynomial

variable {F : Type*} [Field F]

theorem pairIndependent_of_linearIndependent [CharP F 2] {ξ : Fin 3 → Vec 4 F}
    (h : LinearIndependent F ξ) (i j : Fin 3) (hij : i ≠ j) : PairIndependent (ξ i) (ξ j) := by
  have hi : ξ i ≠ 0 := h.ne_zero i
  by_contra hp
  obtain ⟨c, hc⟩ := proportional_of_polarPart_eq_zero hi
    ((not_pairIndependent_iff_polarPart hi).mp hp)
  have h2 : LinearIndependent F ![ξ i, ξ j] := by
    have := h.comp ![i, j] (by
      intro p q hpq; fin_cases p <;> fin_cases q <;> simp_all [eq_comm])
    convert this using 1; ext k; fin_cases k <;> rfl
  have := (LinearIndependent.pair_iff.mp h2) c (-1) (by rw [hc]; simp)
  simp at this

/-- Covectors with prescribed values on three independent covectors. -/
theorem exists_vec_of_values {ξ : Fin 3 → Vec 4 F} (h : LinearIndependent F ξ) (c : Fin 3 → F) :
    ∃ z : Vec 4 F, ∀ i, dot (ξ i) z = c i := by
  let f : Vec 4 F →ₗ[F] (Fin 3 → F) :=
    { toFun := fun z i => dot (ξ i) z
      map_add' := fun z z' => by funext i; simp [dot, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c z => by
        funext i; simp only [dot, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring }
  suffices hs : LinearMap.range f = ⊤ by
    obtain ⟨z, hz⟩ := (LinearMap.range_eq_top.mp hs) c
    exact ⟨z, fun i => congrFun hz i⟩
  by_contra hne
  have hlt : finrank F (LinearMap.range f) < 3 := by
    have hle := Submodule.finrank_le (LinearMap.range f)
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hle
    rcases hle.lt_or_eq with h' | h'
    · exact h'
    · exfalso; apply hne; apply Submodule.eq_top_of_finrank_eq
      rw [h', Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  obtain ⟨l, hl, hperp⟩ := exists_dot_orthogonal_vec _ hlt
  apply hl
  have hzero : ∑ i, l i • ξ i = 0 := by
    funext k
    have := hperp (f (Pi.single k 1)) ⟨_, rfl⟩
    simp only [f, LinearMap.coe_mk, AddHom.coe_mk, dot_single_right] at this
    simpa [Finset.sum_apply, dot] using this
  funext i
  exact Fintype.linearIndependent_iff.mp h l hzero i

section

variable [CharP F 2] [IsAlgClosed F] {P : RegularPairedData F} {Q : CuspFrame P}
  {a b : Vec 4 F} {μ : F}

theorem cuspG_zero (κ μ : F) (eU : Vec 4 F) : cuspG κ μ eU 0 = cuspC κ μ := by simp [cuspG]
theorem cuspG_one (κ μ : F) (eU : Vec 4 F) : cuspG κ μ eU 1 = X ^ 2 * cuspC κ μ := by simp [cuspG]
theorem cuspG_two (κ μ : F) (eU : Vec 4 F) : cuspG κ μ eU 2 = cuspPoly κ eU := by simp [cuspG]
theorem cuspL_zero (κ : F) (h : F[X]) (eL : Vec 4 F) : cuspL κ h eL 0 = X ^ 2 * h := by simp [cuspL]
theorem cuspL_one (κ : F) (h : F[X]) (eL : Vec 4 F) : cuspL κ h eL 1 = X ^ 3 * h := by simp [cuspL]
theorem cuspL_two (κ : F) (h : F[X]) (eL : Vec 4 F) : cuspL κ h eL 2 = cuspPoly κ eL := by simp [cuspL]

/-- The Hodge link between the first two quotient coordinates of the two sides. -/
theorem cusp_hodge_link (Sp : CuspSideForm Q P.x P.y a μ) (Sm : CuspSideForm Q P.x' P.y' b μ)
    (v : Vec 6 F) :
    bil (zornAltPlus v) (Sp.ξ 0) (Sp.ξ 1) = bil (zornAltMinus v) (Sm.ξ 0) (Sm.ξ 1) := by
  have hp := P.plusSide.bil_A v (Sp.ξ 0) (Sp.ξ 1)
  have hm := P.minusSide.bil_A v (Sm.ξ 0) (Sm.ξ 1)
  change bil (zornAltPlus v) _ _ = _ at hp
  change bil (zornAltMinus v) _ _ = _ at hm
  rw [hp, hm]
  apply Finset.sum_congr rfl; intro t _
  change dot (P.α t) v * (dot (Sp.ξ 0) (P.x t) * dot (Sp.ξ 1) (P.y t)) =
    dot (P.α t) v * (dot (Sm.ξ 0) (P.x' t) * dot (Sm.ξ 1) (P.y' t))
  rw [Sp.gram, Sm.gram, cuspG_zero, cuspG_one, cuspG_zero, cuspG_one]

/-- The plus and minus first quotient pairs are mutually orthogonal. -/
theorem cusp_link_perp (Sp : CuspSideForm Q P.x P.y a μ) (Sm : CuspSideForm Q P.x' P.y' b μ)
    (i j : Fin 2) : dot (Sp.ξ i.castSucc) (Sm.ξ j.castSucc) = 0 := by
  have hA : ∀ A, IsAltMatrix A →
      bil A (Sp.ξ 0) (Sp.ξ 1) = bil (hodgeAlt A) (Sm.ξ 0) (Sm.ξ 1) := by
    intro A hA
    obtain ⟨v, rfl⟩ := zornAltPlus_onto hA
    rw [cusp_hodge_link Sp Sm v, zornAltMinus_eq_hodge]
  have hz : ∀ u : Vec 4 F, bil (wedge (Sm.ξ j.castSucc) u) (Sp.ξ 0) (Sp.ξ 1) = 0 := by
    intro u
    rw [hA _ (wedge_isAlt _ _), bil_hodge_wedge_det]
    fin_cases j
    · exact Matrix.det_zero_of_row_eq (i := 0) (j := 2) (by decide) rfl
    · exact Matrix.det_zero_of_row_eq (i := 0) (j := 3) (by decide) rfl
  have hpi := pairIndependent_of_linearIndependent Sp.indep 0 1 (by decide)
  obtain ⟨z1, hz1a, hz1b⟩ := hpi.exists_dual
  obtain ⟨z2, hz2a, hz2b⟩ := hpi.symm.exists_dual
  have e1 := hz z2
  have e2 := hz z1
  rw [bil_wedge, dot_comm' z2 (Sp.ξ 1), hz2a, hz2b] at e1
  rw [bil_wedge, dot_comm' z1 (Sp.ξ 1), hz1b, hz1a] at e2
  have e1' : dot (Sp.ξ 0) (Sm.ξ j.castSucc) = 0 := by simpa using e1
  have e2' : dot (Sp.ξ 1) (Sm.ξ j.castSucc) = 0 := by rw [dot_comm']; simpa using e2
  fin_cases i
  · exact e1'
  · exact e2'

end

end OctonionRank
