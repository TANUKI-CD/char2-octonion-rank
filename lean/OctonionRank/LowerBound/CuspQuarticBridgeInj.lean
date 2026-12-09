import OctonionRank.LowerBound.CuspQuarticBridgeClaimA2

/-! Injectivity facts for the bridge.
* The diagonal roots `γ` are injective on covectors annihilating the common factor.
* The polar roots are semilinear, `ℓ(φ + c²ψ) = ℓφ + c ℓψ`, and injective on covectors
  annihilating the common factor (this uses that the polar span is three-dimensional).
* The injectivity of the Hodge partner map modulo `a` is proved as `ν_inj` in
  `CuspQuarticBridgeFrame`. -/

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

/-- A nonzero covector annihilating `a` has an independent partner annihilating `a`. -/
theorem exists_pair_partner {a φ : Vec 4 F} (ha : a ≠ 0) (hφ : φ ≠ 0) :
    ∃ φ', dot φ' a = 0 ∧ PairIndependent φ φ' := by
  obtain ⟨i₀, hi₀⟩ := exists_ne_zero_coord ha
  let g : Fin 3 → Vec 4 F := fun k => perpVec a i₀ (i₀.succAbove k)
  have hg := perpVec_linearIndependent (a := a) hi₀
  by_contra h
  push Not at h
  have hprop : ∀ k, ∃ c : F, g k = c • φ := by
    intro k
    by_contra hk
    push Not at hk
    exact h (g k) (dot_perpVec _ _ _) (pairIndependent_of_not_proportional hφ hk)
  obtain ⟨c₀, h₀⟩ := hprop 0
  obtain ⟨c₁, h₁⟩ := hprop 1
  have := Fintype.linearIndependent_iff.mp hg ![c₁, -c₀, 0] (by
    simp only [Fin.sum_univ_three]
    change c₁ • g 0 + -c₀ • g 1 + 0 • g 2 = 0
    rw [h₀, h₁, smul_smul, smul_smul, zero_smul, add_zero, mul_comm c₁, neg_mul, neg_smul,
      add_neg_cancel])
  have hc1 : c₁ = 0 := by simpa using this 0
  have hc0 : c₀ = 0 := by simpa using this 1
  have := hg.ne_zero 0
  apply this
  change g 0 = 0
  rw [h₀, hc0, zero_smul]

namespace SideFrame

variable [CharP F 2] [IsAlgClosed F] {P : RegularPairedData F} {s : RegularSide F} {a : Vec 4 F}
  (Q : SideFrame P s a)

/-- The side form through the diagonal roots. -/
theorem bil_A_γ (hα : s.α = P.α) (v : Vec 6 F) {φ ψ : Vec 4 F} (hφ : dot φ a = 0)
    (hψ : dot ψ a = 0) : bil (s.A v) φ ψ = bil (P.X v) (Q.γ φ) (Q.γ ψ) := by
  rw [s.bil_A, P.bil_X, hα]
  exact Finset.sum_congr rfl fun t _ => by rw [Q.hγ φ ψ hφ hψ t]

/-- `γ` is injective on covectors annihilating `a`. -/
theorem γ_inj (hα : s.α = P.α) (ha : a ≠ 0) {φ : Vec 4 F} (hφ : dot φ a = 0)
    (h0 : Q.γ φ = 0) : φ = 0 := by
  by_contra hne
  obtain ⟨φ', hφ', hp⟩ := exists_pair_partner ha hne
  obtain ⟨u, u', e1, e2, e3, e4⟩ := exists_dual_pair hp
  obtain ⟨v, hv⟩ := s.onto (wedge u u') (wedge_isAlt u u')
  have h := Q.bil_A_γ hα v hφ hφ'
  rw [hv, h0, bil_wedge] at h
  have : bil (P.X v) 0 (Q.γ φ') = 0 := by simp [bil]
  rw [this, dot_comm' φ u, dot_comm' φ u', e1, e2, e3, e4] at h
  norm_num at h

/-- `ℓ` is semilinear. -/
theorem ℓ_semi (φ ψ : Vec 4 F) (c : F) : Q.ℓ (φ + c ^ 2 • ψ) = Q.ℓ φ + c • Q.ℓ ψ := by
  have key : ∀ t, dot (Q.ℓ (φ + c ^ 2 • ψ) - (Q.ℓ φ + c • Q.ℓ ψ)) (P.r t) = 0 := by
    intro t
    have e1 := Q.hℓ (φ + c ^ 2 • ψ) t
    have e2 := Q.hℓ φ t
    have e3 := Q.hℓ ψ t
    have hsub : dot (Q.ℓ (φ + c ^ 2 • ψ) - (Q.ℓ φ + c • Q.ℓ ψ)) (P.r t) =
        dot (Q.ℓ (φ + c ^ 2 • ψ)) (P.r t) - (dot (Q.ℓ φ) (P.r t) + c * dot (Q.ℓ ψ) (P.r t)) := by
      simp only [dot, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sub_mul, add_mul,
        Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    rw [hsub]
    apply eq_of_sq_eq_sq_char_two
    have hd : ∀ z : Vec 4 F, dot (φ + c ^ 2 • ψ) z = dot φ z + c ^ 2 * dot ψ z := by
      intro z; simp [dot, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    rw [hd, hd] at e1
    have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
    linear_combination -e1 + e2 + c ^ 2 * e3 +
      (dot (Q.ℓ φ) (P.r t) + c * dot (Q.ℓ ψ) (P.r t)) *
        (dot (Q.ℓ φ) (P.r t) + c * dot (Q.ℓ ψ) (P.r t) - dot (Q.ℓ (φ + c ^ 2 • ψ)) (P.r t)) * h2
      - c * dot (Q.ℓ φ) (P.r t) * dot (Q.ℓ ψ) (P.r t) * h2
  exact sub_eq_zero.mp (P.r_four _ (Finset.univ.filter fun t : Fin 10 => t.val < 4) (by decide)
    (fun t _ => key t))

end SideFrame

/-- A polar part through the common factor is a wedge with it. -/
theorem polar_mem_wedge [CharP F 2] {a x y : Vec 4 F} (ha : a ≠ 0)
    (hcf : PairIndependent x y → a ∈ Submodule.span F {x, y}) :
    ∃ u, RegularSide.polarPart (dyadMatrix x y) = wedge a u := by
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  by_cases hp : PairIndependent x y
  · obtain ⟨c, d, hcd⟩ := Submodule.mem_span_pair.mp (hcf hp)
    by_cases hc : c = 0
    · have hd : d ≠ 0 := by rintro rfl; apply ha; rw [← hcd, hc]; simp
      refine ⟨d⁻¹ • x, ?_⟩
      ext i j
      rw [polarPart_dyadMatrix, wedge_apply, ← hcd, hc]
      simp only [zero_smul, zero_add, Pi.smul_apply, smul_eq_mul]
      field_simp
      ring
    · refine ⟨c⁻¹ • y, ?_⟩
      ext i j
      rw [polarPart_dyadMatrix, wedge_apply, ← hcd]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp
      linear_combination (-(d * y i * y j)) * h2
  · refine ⟨0, ?_⟩
    rcases eq_or_ne x 0 with hx0 | hx0
    · ext i j; simp [polarPart_dyadMatrix, wedge_apply, hx0]
    · rw [(not_pairIndependent_iff_polarPart hx0).mp hp]
      ext i j; simp [wedge_apply]

namespace SideFrame

variable [CharP F 2] [IsAlgClosed F] {P : RegularPairedData F} {s : RegularSide F} {a : Vec 4 F}
  (Q : SideFrame P s a)

/-- The polar roots are injective on covectors annihilating `a`. -/
theorem ℓ_inj (ha : a ≠ 0) (hcf : ∀ t, PairIndependent (s.x t) (s.y t) →
      a ∈ Submodule.span F {s.x t, s.y t})
    (hpol : finrank F s.polarSpan = 3) {φ : Vec 4 F} (hφ : dot φ a = 0) (h0 : Q.ℓ φ = 0) :
    φ = 0 := by
  classical
  let f : Matrix (Fin 4) (Fin 4) F →ₗ[F] F :=
    { toFun := fun M => bil M Q.χ φ
      map_add' := fun M N => by simp only [bil, Matrix.add_apply, mul_add, add_mul,
        Finset.sum_add_distrib]
      map_smul' := fun c M => by
        simp only [bil, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring }
  have hf : ∀ M ∈ s.polarSpan, f M = 0 := by
    intro M hM
    refine Submodule.span_induction (p := fun M _ => f M = 0) ?_ (by simp) ?_ ?_ hM
    · rintro _ ⟨t, rfl⟩
      change bil (RegularSide.polarPart (s.dyad t)) Q.χ φ = 0
      have e := Q.hℓ φ t
      rw [h0] at e
      have : bil (RegularSide.polarPart (s.dyad t)) Q.χ φ =
          dot Q.χ (s.x t) * dot φ (s.y t) + dot φ (s.x t) * dot Q.χ (s.y t) := by
        simp only [bil, RegularSide.polarPart_apply, RegularSide.dyad, dot, Fin.sum_univ_four]
        ring
      rw [this, e]; simp [dot]
    · intro M N _ _ hM hN; rw [map_add, hM, hN, add_zero]
    · intro c M _ hM; rw [map_smul, hM, smul_zero]
  -- the polar span is the space of wedges with `a`
  have hle : s.polarSpan ≤ LinearMap.range (BridgeIn.wedgeL a) := by
    rw [RegularSide.polarSpan, Submodule.span_le]
    rintro _ ⟨t, rfl⟩
    obtain ⟨u, hu⟩ := polar_mem_wedge (x := s.x t) (y := s.y t) ha (hcf t)
    exact ⟨u, hu.symm⟩
  have hr3 : finrank F (LinearMap.range (BridgeIn.wedgeL a)) ≤ 3 := by
    have h := LinearMap.finrank_range_add_finrank_ker (BridgeIn.wedgeL a)
    have hk : 1 ≤ finrank F (LinearMap.ker (BridgeIn.wedgeL a)) := by
      rw [Nat.one_le_iff_ne_zero, ne_eq, Submodule.finrank_eq_zero]
      intro hb
      have hmem : a ∈ LinearMap.ker (BridgeIn.wedgeL a) := by
        rw [LinearMap.mem_ker]; ext i j
        simp [BridgeIn.wedgeL, wedge_apply]
        linear_combination a i * a j * (CharP.cast_eq_zero F 2 : ((2 : ℕ) : F) = 0)
      rw [hb] at hmem
      exact ha ((Submodule.mem_bot F).mp hmem)
    rw [Module.finrank_fin_fun] at h
    omega
  have heq : s.polarSpan = LinearMap.range (BridgeIn.wedgeL a) :=
    Submodule.eq_of_le_of_finrank_le hle (by omega)
  funext i
  have hmem : wedge a (Pi.single i 1) ∈ s.polarSpan := by
    rw [heq]; exact ⟨_, rfl⟩
  have h := hf _ hmem
  change bil (wedge a (Pi.single i 1)) Q.χ φ = 0 at h
  rw [bil_wedge, dot_single_left', dot_comm' a φ, hφ, zero_mul, add_zero] at h
  exact (mul_eq_zero.mp h).resolve_right Q.hχ

end SideFrame

end OctonionRank
