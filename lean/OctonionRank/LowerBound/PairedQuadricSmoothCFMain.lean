import OctonionRank.LowerBound.PairedQuadricSmoothCF

/-! Assembly of the smooth–common-factor exclusion. -/

namespace OctonionRank

open Module Matrix RegularSide

variable {F : Type*} [Field F]

/-- Square root of a product of two linear combinations of the diagonal of a symmetric rank-one
matrix, in characteristic two. -/
theorem sqrt_combination [CharP F 2] (d00 d11 d01 : F) (B : Fin 3 → Fin 3 → F)
    (r q : Fin 3 → F) (h01 : d01 ^ 2 = d00 * d11)
    (h00 : d00 = ∑ k, r k ^ 2 * B k k) (h11 : d11 = ∑ k, q k ^ 2 * B k k)
    (hB : ∀ k l, B k l ^ 2 = B k k * B l l) :
    d01 = ∑ k, ∑ l, r k * q l * B k l := by
  have : (d01 - ∑ k, ∑ l, r k * q l * B k l) ^ 2 = 0 := by
    rw [h00, h11] at h01
    simp only [Fin.sum_univ_three] at h01 ⊢
    linear_combination (norm := char2_ring) h01 +
      r 0 ^ 2 * q 0 ^ 2 * hB 0 0 + r 0 ^ 2 * q 1 ^ 2 * hB 0 1 + r 0 ^ 2 * q 2 ^ 2 * hB 0 2 +
      r 1 ^ 2 * q 0 ^ 2 * hB 1 0 + r 1 ^ 2 * q 1 ^ 2 * hB 1 1 + r 1 ^ 2 * q 2 ^ 2 * hB 1 2 +
      r 2 ^ 2 * q 0 ^ 2 * hB 2 0 + r 2 ^ 2 * q 1 ^ 2 * hB 2 1 + r 2 ^ 2 * q 2 ^ 2 * hB 2 2
  exact sub_eq_zero.mp (pow_eq_zero_iff (by norm_num) |>.mp this)

/-- Diagonal entries of the lower block. -/
def diag3 : Matrix (Fin 4) (Fin 4) F →ₗ[F] (Fin 3 → F) where
  toFun D k := D k.succ k.succ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The first row of the polar part. -/
def polarRow : Matrix (Fin 4) (Fin 4) F →ₗ[F] (Fin 3 → F) where
  toFun D k := D 0 k.succ + D k.succ 0
  map_add' D E := by funext k; simp; ring
  map_smul' c D := by funext k; simp; ring

theorem diag3_alt (M : Matrix (Fin 4) (Fin 4) F) (hM : IsAltMatrix M) : diag3 M = 0 := by
  funext k; exact hM.1 k.succ

theorem polarRow_alt [CharP F 2] (M : Matrix (Fin 4) (Fin 4) F) (hM : IsAltMatrix M) :
    polarRow M = 0 := by
  funext k
  change M 0 k.succ + M k.succ 0 = 0
  rw [hM.2 k.succ 0, CharTwo.add_self_eq_zero]

namespace RegularSide

/-- Normalization of a side of common-factor type: the common vector becomes `e₀`. -/
theorem cf_normalize [CharP F 2] {s : RegularSide F} (hx : ∀ t, s.x t ≠ 0)
    {a : Vec 4 F} (ha0 : a ≠ 0)
    (haP : ∀ t, PairIndependent (s.x t) (s.y t) → a ∈ Submodule.span F {s.x t, s.y t}) :
    ∃ (Z : Matrix (Fin 4) (Fin 4) F) (hZ : IsUnit Z), ∀ t (i j : Fin 3),
      (s.congr Z hZ).x t i.succ * (s.congr Z hZ).y t j.succ =
        (s.congr Z hZ).x t j.succ * (s.congr Z hZ).y t i.succ := by
  obtain ⟨Z, hZ, hZa⟩ := exists_matrix_first_standard ha0
  refine ⟨Z, hZ, ?_⟩
  have hconc : ∀ t, PairIndependent ((s.congr Z hZ).x t) ((s.congr Z hZ).y t) →
      (Pi.single 0 1 : Vec 4 F) ∈ Submodule.span F {(s.congr Z hZ).x t, (s.congr Z hZ).y t} := by
    intro t ht
    obtain ⟨α, β, hαβ⟩ := Submodule.mem_span_pair.mp (haP t (pairIndependent_of_mulVec ht (hx t)))
    refine Submodule.mem_span_pair.mpr ⟨α, β, ?_⟩
    rw [← hZa, ← hαβ]
    change α • Z.mulVec (s.x t) + β • Z.mulVec (s.y t) = Z.mulVec (α • s.x t + β • s.y t)
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  exact (s.congr Z hZ).conc_proj (s.congr_x_ne_zero Z hZ hx) hconc

/-- A side in smooth normal form cannot be Hodge-paired with a side of common-factor type. -/
theorem smooth_cf_pair_false [CharP F 2] [IsAlgClosed F] {s₁ s₂ : RegularSide F}
    (hp : HodgePaired s₁ s₂) (h₁ : s₁.SmoothSide) (hx₂ : ∀ t, s₂.x t ≠ 0)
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
  set N := h₁.nodes with hN
  obtain ⟨gΛ, hgΛ⟩ := s₁.factor_cross s hp'.1 h₁.ind h₁.four diag3 diag3_alt
  obtain ⟨gM, hgM⟩ := s₁.factor_cross s hp'.1 h₁.ind h₁.four polarRow polarRow_alt
  let Λ := gΛ ∘ₗ embedSmooth
  let M := gM ∘ₗ embedSmooth
  have hu : ∀ t, embedSmooth (N.u t) = polarPart (s₁.dyad t) := fun t =>
    embedSmooth_blockU (polar_isAlt s₁ t) (h₁.smooth t)
  have hΛ : ∀ t, Λ (N.u t) = s.concDiag t := by
    intro t; simp only [Λ, LinearMap.comp_apply, hu, ← hgΛ]; rfl
  have hM : ∀ t, M (N.u t) = s.concLine t := by
    intro t; simp only [M, LinearMap.comp_apply, hu, ← hgM]; rfl
  have hrel : ∀ t k l, Λ (N.u t) k * M (N.u t) l ^ 2 = Λ (N.u t) l * M (N.u t) k ^ 2 := by
    intro t k l; rw [hΛ, hM]; exact conc_rel hproj t k l
  have hMind : ∀ ν : Fin 3 → F, (∀ t, ∑ k, ν k * M (N.u t) k = 0) → ν = 0 := fun ν h =>
    hMind' ν fun t => by rw [← hM]; exact h t
  have hΛind : ∀ ν : Fin 3 → F, (∀ t, ∑ k, ν k * Λ (N.u t) k = 0) → ν = 0 := fun ν h =>
    hΛind' ν fun t => by rw [← hΛ]; exact h t
  have hconic : ∀ (Q : Fin 3 → Fin 3 → F) (g : Fin 10 → Fin 3 → F) (ρ : Fin 10 → F),
      (∃ y, quad3 Q y ≠ 0) → (∀ t, quad3 Q (g t) = 0) → (∀ t k, Λ (N.u t) k = ρ t * g t k ^ 2) →
      False := by
    intro Q g ρ h1 h2 h3
    exact s.cf_conic_false hproj Q g ρ h1 h2 (fun t k => by
      have := h3 t k; rw [hΛ] at this; exact this)
  -- the two square-coefficient maps factor through `Λ`
  obtain ⟨ΘP, hΘP⟩ : ∃ Θ : (Fin 3 → F) →ₗ[F] (Fin 2 → F), ∀ t, N.LP (N.u t) = Θ (s.concDiag t) := by
    rcases N.cf_dichotomy_nodes Λ M hrel hMind hΛind with ⟨Θ, hΘ⟩ | ⟨Q, g, ρ, h1, h2, h3⟩
    · exact ⟨Θ, fun t => by rw [hΘ, hΛ]⟩
    · exact (hconic Q g ρ h1 h2 h3).elim
  obtain ⟨ΘQ, hΘQ⟩ : ∃ Θ : (Fin 3 → F) →ₗ[F] (Fin 2 → F), ∀ t, N.LQ (N.u t) = Θ (s.concDiag t) := by
    have hsw : ∀ t, transposeLin (N.swap.u t) = N.u t := fun t => Matrix.transpose_transpose _
    rcases N.swap.cf_dichotomy_nodes (Λ ∘ₗ transposeLin) (M ∘ₗ transposeLin)
        (fun t k l => by simp only [LinearMap.comp_apply, hsw]; exact hrel t k l)
        (fun ν h => hMind ν fun t => by simpa only [LinearMap.comp_apply, hsw] using h t)
        (fun ν h => hΛind ν fun t => by simpa only [LinearMap.comp_apply, hsw] using h t) with
      ⟨Θ, hΘ⟩ | ⟨Q, g, ρ, h1, h2, h3⟩
    · refine ⟨Θ, fun t => ?_⟩
      have := hΘ t
      simp only [LinearMap.comp_apply, hsw, hΛ] at this
      rw [← this]; rfl
    · exact (hconic Q g ρ h1 h2 fun t k => by
        simpa only [LinearMap.comp_apply, hsw] using h3 t k).elim
  -- coefficients and square roots
  have hcoef : ∀ (Θ : (Fin 3 → F) →ₗ[F] (Fin 2 → F)) (z : Fin 3 → F) (i : Fin 2),
      Θ z i = ∑ k, Θ (Pi.single k 1) i * z k := by
    intro Θ z i
    have : z = ∑ k, z k • (Pi.single k 1 : Fin 3 → F) := by
      funext j; simp [Pi.single_apply]
    conv_lhs => rw [this]
    simp [map_sum, map_smul, mul_comm]
  choose r₀ hr₀ using fun k => IsAlgClosed.exists_pow_nat_eq (ΘP (Pi.single k 1) 0) (by norm_num : 0 < 2)
  choose r₁ hr₁ using fun k => IsAlgClosed.exists_pow_nat_eq (ΘP (Pi.single k 1) 1) (by norm_num : 0 < 2)
  choose q₀ hq₀ using fun k => IsAlgClosed.exists_pow_nat_eq (ΘQ (Pi.single k 1) 0) (by norm_num : 0 < 2)
  choose q₁ hq₁ using fun k => IsAlgClosed.exists_pow_nat_eq (ΘQ (Pi.single k 1) 1) (by norm_num : 0 < 2)
  have hB : ∀ t (k l : Fin 3), (s.dyad t k.succ l.succ) ^ 2 =
      s.dyad t k.succ k.succ * s.dyad t l.succ l.succ := by
    intro t k l
    have := hproj t k l
    simp only [dyad]
    linear_combination (s.x t k.succ * s.y t l.succ) * this
  have hLP : ∀ t, N.LP (N.u t) = ![s₁.dyad t 0 0, s₁.dyad t 1 1] := fun t =>
    h₁.exists_LP.choose_spec t
  have hLQ : ∀ t, N.LQ (N.u t) = ![s₁.dyad t 2 2, s₁.dyad t 3 3] := fun t =>
    h₁.exists_LQ.choose_spec t
  obtain ⟨hα', Y, c, hY, hc, hA⟩ := hp'
  apply smooth_cf_final s₁ s hα' Y c hY hc hA (fun k l => r₀ k * r₁ l) (fun k l => q₀ k * q₁ l)
  · intro t
    have e0 := congrFun (hLP t) 0; have e1 := congrFun (hLP t) 1
    rw [hΘP, hcoef] at e0 e1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at e0 e1
    have h01 : (s₁.dyad t 0 1) ^ 2 = s₁.dyad t 0 0 * s₁.dyad t 1 1 := by
      have := (h₁.smooth t).1
      simp only [polarPart_apply, dyad] at this ⊢
      linear_combination (norm := char2_ring) (s₁.x t 0 * s₁.y t 1) * this
    have := sqrt_combination _ _ _ (fun k l => s.dyad t k.succ l.succ) r₀ r₁ h01
      (by rw [← e0]; simp only [hr₀, concDiag, dyad]) (by rw [← e1]; simp only [hr₁, concDiag, dyad])
      (hB t)
    rw [this]
    simp only [blockFun, LinearMap.coe_mk, AddHom.coe_mk]
  · intro t
    have e0 := congrFun (hLQ t) 0; have e1 := congrFun (hLQ t) 1
    rw [hΘQ, hcoef] at e0 e1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at e0 e1
    have h23 : (s₁.dyad t 2 3) ^ 2 = s₁.dyad t 2 2 * s₁.dyad t 3 3 := by
      have := (h₁.smooth t).2
      simp only [polarPart_apply, dyad] at this ⊢
      linear_combination (norm := char2_ring) (s₁.x t 2 * s₁.y t 3) * this
    have := sqrt_combination _ _ _ (fun k l => s.dyad t k.succ l.succ) q₀ q₁ h23
      (by rw [← e0]; simp only [hq₀, concDiag, dyad]) (by rw [← e1]; simp only [hq₁, concDiag, dyad])
      (hB t)
    rw [this]
    simp only [blockFun, LinearMap.coe_mk, AddHom.coe_mk]

end RegularSide

end OctonionRank
