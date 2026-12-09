import OctonionRank.LowerBound.PairedQuadricConeCFCore

/-! Assembly of the cone–common-factor exclusion: a side in cone normal form cannot be
Hodge-paired with a side of common-factor type. -/

namespace OctonionRank

open Module Matrix Polynomial RegularSide

variable {F : Type*} [Field F]

namespace RegularSide

/-- A side in cone normal form cannot be Hodge-paired with a side of common-factor type. -/
theorem cone_cf_pair_false [CharP F 2] [IsAlgClosed F] {s₁ s₂ : RegularSide F}
    (hp : HodgePaired s₁ s₂) (h₁ : s₁.ConeSide) (hx₂ : ∀ t, s₂.x t ≠ 0)
    (hcf : s₂.CommonFactor F) : False := by
  classical
  obtain ⟨a, ha0, haP⟩ := hcf.2
  obtain ⟨Z, hZ, hproj⟩ := cf_normalize hx₂ ha0 haP
  set s := s₂.congr Z hZ with hsdef
  have hp' : HodgePaired s₁ s := hp.congr_right Z hZ
  have h3 : finrank F s.polarSpan = 3 := by rw [hsdef, s₂.congr_polarSpan_finrank]; exact hcf.1
  have hpol := conc_polar hproj
  have hspan : Submodule.span F (Set.range s.concLine) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← s.finrank_polarSpan_firstRow hpol, h3]; simp
  have hMind' : ∀ ν : Fin 3 → F, (∀ t, ∑ k, ν k * s.concLine t k = 0) → ν = 0 := by
    intro ν hν
    let φ : (Fin 3 → F) →ₗ[F] F :=
      { toFun := fun z => ∑ k, ν k * z k
        map_add' := fun z w => by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c z => by simp [Finset.mul_sum]; apply Finset.sum_congr rfl;
                                   intro k _; ring }
    have hle : Submodule.span F (Set.range s.concLine) ≤ LinearMap.ker φ := by
      rw [Submodule.span_le]; rintro _ ⟨t, rfl⟩; exact hν t
    rw [hspan] at hle
    funext k
    have := hle (Submodule.mem_top (x := Pi.single k 1))
    simpa [φ, Pi.single_apply] using this
  have hΛind' : ∀ ν : Fin 3 → F, (∀ t, ∑ k, ν k * s.concDiag t k = 0) → ν = 0 := by
    intro ν hν
    choose μ hμ using fun k => IsAlgClosed.exists_pow_nat_eq (ν k) (by norm_num : 0 < 2)
    have := s.cf_diag_square_zero hproj μ (fun t => by
      have := hν t; simp only [concDiag, ← hμ] at this; exact this)
    funext k; rw [← hμ k, this]; simp
  -- the cone chart
  set C₁ := h₁.nodes with hC₁
  obtain ⟨γ, hα3, hc, hinj, hA, hAB, hP10⟩ := C₁.exists_chart_graph
  set N := C₁.transform γ with hN
  set K := N.curve hc hinj hA with hK
  obtain ⟨gΛ, hgΛ⟩ := s₁.factor_cross s hp'.1 h₁.ind h₁.four diag3 diag3_alt
  obtain ⟨gM, hgM⟩ := s₁.factor_cross s hp'.1 h₁.ind h₁.four polarRow polarRow_alt
  let Λ := gΛ ∘ₗ embedCone ∘ₗ ConeNodes.chartInv γ
  let M := gM ∘ₗ embedCone ∘ₗ ConeNodes.chartInv γ
  have hw : ∀ t, embedCone (ConeNodes.chartInv γ (K.w t)) = polarPart (s₁.dyad t) := by
    intro t
    show embedCone (ConeNodes.chartInv γ (ConeNodes.chartLin γ
      (coneCoords (polarPart (s₁.dyad t))))) = _
    rw [ConeNodes.chartInv_chartLin, embedCone_coneCoords (polar_isAlt s₁ t) (h₁.cone t)]
  have hΛ : ∀ t, Λ (K.w t) = s.concDiag t := by
    intro t; simp only [Λ, LinearMap.comp_apply, hw, ← hgΛ]; rfl
  have hM : ∀ t, M (K.w t) = s.concLine t := by
    intro t; simp only [M, LinearMap.comp_apply, hw, ← hgM]; rfl
  have hrel : ∀ t k l, Λ (K.w t) k * M (K.w t) l ^ 2 = Λ (K.w t) l * M (K.w t) k ^ 2 := by
    intro t k l; rw [hΛ, hM]; exact conc_rel hproj t k l
  have hMind : ∀ ν : Fin 3 → F, (∀ t, ∑ k, ν k * M (K.w t) k = 0) → ν = 0 := fun ν h =>
    hMind' ν fun t => by rw [← hM]; exact h t
  have hΛind : ∀ ν : Fin 3 → F, (∀ t, ∑ k, ν k * Λ (K.w t) k = 0) → ν = 0 := fun ν h =>
    hΛind' ν fun t => by rw [← hΛ]; exact h t
  rcases K.curve_cross Λ M hrel hMind hΛind with ⟨Q, g, ρ, h1, h2, h3⟩ |
      ⟨a, c, ra, rc, ⟨k, hk⟩, hra, hrc, hO1, hO2, hO3⟩
  · exact s.cf_conic_false hproj Q g ρ h1 h2 (fun t k => by
      have := h3 t k; rw [hΛ] at this; exact this)
  obtain ⟨v, -, hPv⟩ := N.P10_eq_node hc hinj hA hP10
  -- node values of the coordinate functionals
  have eΛ : ∀ t l, Λ (N.w t) l = K.κ t * (N.onC (coordLin Λ l)).eval (N.nx t) :=
    fun t l => K.node (coordLin Λ l) t
  have eM : ∀ t l, M (N.w t) l = K.κ t * (N.onC (coordLin M l)).eval (N.nx t) :=
    fun t l => K.node (coordLin M l) t
  have hdeg : ∀ (u u' : Fin 4 → F) (n : ℕ), n ≤ 2 →
      (X ^ n * N.pol u + N.pol u').natDegree < Fintype.card (Fin 10) := by
    intro u u' n hn
    have h1 := N.pol_natDegree u; have h2 := N.pol_natDegree u'
    have : (X ^ n * N.pol u + N.pol u').natDegree ≤ 6 :=
      (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by
        rw [natDegree_X_pow]; omega)) (by omega))
    simp; omega
  apply N.cf_core hα3 hAB (fun j => ∑ l, c l * Λ (Pi.single j 1) l)
    (fun j => ∑ l, a l * Λ (Pi.single j 1) l) (fun j => ∑ l, rc l * M (Pi.single j 1) l)
    (fun j => ∑ l, ra l * M (Pi.single j 1) l) (fun j => M (Pi.single j 1) k)
    (fun j => Λ (Pi.single j 1) k) v (vecCross3 c a k) hk K.P hPv
  · apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hinj
    · intro t
      have ho : N.nx t ^ 2 * ∑ k, c k * Λ (N.w t) k + ∑ k, a k * Λ (N.w t) k = 0 := hO1 t
      rw [← N.sum_onC, ← N.sum_onC]
      simp only [eval_add, eval_mul, eval_pow, eval_X, eval_finsetSum, eval_C]
      simp only [eΛ, Fin.sum_univ_three] at ho ⊢
      apply mul_left_cancel₀ (K.κ_ne t)
      rw [mul_zero]
      linear_combination ho
    · simpa using hdeg _ _ 2 le_rfl
  · apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hinj
    · intro t
      have ho : ∑ k, (ra k + N.nx t * rc k) * M (N.w t) k = 0 := hO2 t
      rw [← N.sum_onC, ← N.sum_onC]
      simp only [eval_add, eval_mul, eval_pow, eval_X, eval_finsetSum, eval_C]
      simp only [eM, Fin.sum_univ_three] at ho ⊢
      apply mul_left_cancel₀ (K.κ_ne t)
      rw [mul_zero]
      linear_combination ho
    · rw [add_comm]; simpa using hdeg _ _ 1 (by norm_num)
  · have := hO3 k
    change (∑ l, C (c l) * N.onC (coordLin Λ l)) * N.onC (coordLin M k) ^ 2 +
      N.onC (coordLin Λ k) * (∑ l, C (rc l) * N.onC (coordLin M l)) ^ 2 = K.P * C _ at this
    rw [N.sum_onC, N.sum_onC, N.onC_coordLin, N.onC_coordLin] at this
    exact this

end RegularSide

end OctonionRank
