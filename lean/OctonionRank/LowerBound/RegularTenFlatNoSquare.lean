import OctonionRank.LowerBound.RegularTenFlatNoSquareSetup

/-! No side of square type. Project the paired side modulo its common factor `a`.
The projected dyads are symmetric of rank at most one, so they equal `γ D γᵀ` for the square
dyads `D` and the coordinatewise square root `γ` of a linear map. Hence the projection of the
Hodge dual of `A` is `γ A γᵀ` for every alternating `A`. For `b` in the kernel of `γ`, all
Hodge duals of `b ∧ w` then have common factor `a`, which is impossible. This replaces the
paper's comparison of the two kernels. -/

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

theorem diag_congr_alt_zero [CharP F 2] {m : ℕ} (π : Matrix (Fin m) (Fin 4) F)
    {A : Matrix (Fin 4) (Fin 4) F} (hA : IsAltMatrix A) (i : Fin m) :
    (π * A * π.transpose) i i = 0 := by
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
  rw [hA.1 0, hA.1 1, hA.1 2, hA.1 3, hA.2 1 0, hA.2 2 0, hA.2 3 0, hA.2 2 1, hA.2 3 1, hA.2 3 2]
  linear_combination (π i 0 * π i 1 * A 0 1 + π i 0 * π i 2 * A 0 2 + π i 0 * π i 3 * A 0 3 +
    π i 1 * π i 2 * A 1 2 + π i 1 * π i 3 * A 1 3 + π i 2 * π i 3 * A 2 3) * h2

/-- Proportional vectors with prescribed diagonal products. -/
theorem prop_dyad_eq [CharP F 2] {m : ℕ} {u v r : Fin m → F}
    (hp : ∀ i j, u i * v j = u j * v i) (hd : ∀ i, u i * v i = r i ^ 2) (i j : Fin m) :
    u i * v j = r i * r j := by
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have : (u i * v j - r i * r j) ^ 2 = 0 := by
    have e : (u i * v j) ^ 2 = (r i * r j) ^ 2 := by
      calc (u i * v j) ^ 2 = (u i * v j) * (u j * v i) := by rw [← hp i j]; ring
        _ = (u i * v i) * (u j * v j) := by ring
        _ = (r i * r j) ^ 2 := by rw [hd i, hd j]; ring
    linear_combination e + (-(u i * v j * (r i * r j)) + (r i * r j) ^ 2) * h2
  exact sub_eq_zero.mp (pow_eq_zero_iff (by norm_num) |>.mp this)

theorem congr_dyad_apply {m : ℕ} (π : Matrix (Fin m) (Fin 4) F) (x y : Vec 4 F) (i j : Fin m) :
    (π * dyadMatrix x y * π.transpose) i j = π.mulVec x i * π.mulVec y j := by
  have : dyadMatrix x y = Matrix.vecMulVec x y := by ext a b; rfl
  rw [this, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose]
  rfl

theorem congr_polar_apply {m : ℕ} (π : Matrix (Fin m) (Fin 4) F) (x y : Vec 4 F) (i j : Fin m) :
    (π * RegularSide.polarPart (dyadMatrix x y) * π.transpose) i j =
      π.mulVec x i * π.mulVec y j + π.mulVec y i * π.mulVec x j := by
  have hp : RegularSide.polarPart (dyadMatrix x y) = dyadMatrix x y + dyadMatrix y x := by
    ext p q; rw [RegularSide.polarPart_apply]; simp [Matrix.add_apply, dyadMatrix]; ring
  rw [hp]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
  rw [congr_dyad_apply, congr_dyad_apply]

theorem polarPart_dyad_smul_self [CharP F 2] (a : Vec 4 F) (c : F) :
    RegularSide.polarPart (dyadMatrix a (c • a)) = 0 := by
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  ext i j
  rw [polarPart_dyadMatrix]
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.zero_apply]
  linear_combination (c * a i * a j) * h2

theorem polarPart_dyad_sum_right {n : ℕ} (a : Vec 4 F) (c : Fin n → F) (z : Fin n → Vec 4 F) :
    RegularSide.polarPart (dyadMatrix a (∑ k, c k • z k)) =
      ∑ k, c k • RegularSide.polarPart (dyadMatrix a (z k)) := by
  ext i j
  simp only [polarPart_dyadMatrix, Matrix.sum_apply, Matrix.smul_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

namespace RegularSide

variable (s₁ s₂ : RegularSide F)

/-- Projection identity: for alternating `A`, the projection modulo the common factor of the
Hodge dual of `A` is `γ A γᵀ`. -/
theorem square_pair_projection [CharP F 2] [IsAlgClosed F] (hα : ∀ t, s₂.α t = s₁.α t)
    (hA : ∀ v, s₂.A v = hodgeAlt (s₁.A v)) (hind₁ : LinearIndependent F s₁.dyad)
    (hx₁ : ∀ t, s₁.x t ≠ 0) (hy₁ : ∀ t, s₁.y t ≠ 0) (hx₂ : ∀ t, s₂.x t ≠ 0)
    (hsq : ∀ t, polarPart (s₁.dyad t) = 0) (Z : Matrix (Fin 4) (Fin 4) F) (hZ : IsUnit Z)
    (hconc : ∀ t, PairIndependent ((s₂.congr Z hZ).x t) ((s₂.congr Z hZ).y t) →
      (Pi.single 0 1 : Vec 4 F) ∈ Submodule.span F {(s₂.congr Z hZ).x t, (s₂.congr Z hZ).y t}) :
    ∃ γ : Matrix (Fin 3) (Fin 4) F, ∀ A, IsAltMatrix A →
      (fun i j : Fin 3 => (Z * hodgeAlt A * Z.transpose) i.succ j.succ) =
        γ * A * γ.transpose := by
  classical
  let π : Matrix (Fin 3) (Fin 4) F := fun i j => Z i.succ j
  have hπ (M : Matrix (Fin 4) (Fin 4) F) (i j : Fin 3) :
      (π * M * π.transpose) i j = (Z * M * Z.transpose) i.succ j.succ := rfl
  have hprop (t : Fin 10) (i j : Fin 3) :
      π.mulVec (s₂.x t) i * π.mulVec (s₂.y t) j = π.mulVec (s₂.x t) j * π.mulVec (s₂.y t) i :=
    (s₂.congr Z hZ).conc_proj (s₂.congr_x_ne_zero Z hZ hx₂) hconc t i j
  let g : (Fin 10 → F) →ₗ[F] (Fin 3 → F) :=
    { toFun := fun σ i => (π * s₂.combSig σ * π.transpose) i i
      map_add' := fun σ τ => by funext i; simp [map_add, Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c σ => by funext i; simp [map_smul] }
  obtain ⟨Γ, hΓ⟩ := exists_factor_through s₁.diagSig g (s₁.diagSig_surjective hx₁ hy₁ hsq)
    (fun σ hσ => by
      obtain ⟨-, h⟩ := square_comb_hodge s₁ s₂ hα hA hind₁ hsq σ hσ
      funext i
      change (π * s₂.combSig σ * π.transpose) i i = 0
      rw [h]
      exact diag_congr_alt_zero π (hodgeAlt_isAlt _) i)
  let Γm : Matrix (Fin 3) (Fin 4) F := fun i j => Γ (Pi.single j 1) i
  have hΓm (d : Fin 4 → F) (i : Fin 3) : Γ d i = ∑ j, Γm i j * d j := by
    conv_lhs => rw [show d = ∑ j, d j • (Pi.single j 1 : Fin 4 → F) by
      funext k; simp [Finset.sum_apply, Pi.single_apply]]
    simp [map_sum, map_smul, Finset.sum_apply, Γm, mul_comm]
  let sq : F → F := fun z => Classical.choose (IsAlgClosed.exists_pow_nat_eq z (by norm_num : 0 < 2))
  have hsq2 (z : F) : sq z ^ 2 = z :=
    Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq z (by norm_num : 0 < 2))
  let γ : Matrix (Fin 3) (Fin 4) F := fun i j => sq (Γm i j)
  refine ⟨γ, fun A hA' => ?_⟩
  have : ExpChar F 2 := ExpChar.prime Nat.prime_two
  -- the projected dyads
  have hF2 (t : Fin 10) : ∃ c : F, s₁.y t = c • s₁.x t ∧ ∀ i j,
      π.mulVec (s₂.x t) i * π.mulVec (s₂.y t) j =
        c * (γ.mulVec (s₁.x t) i * γ.mulVec (s₁.x t) j) := by
    obtain ⟨c, hc⟩ := proportional_of_polarPart_eq_zero (hx₁ t) (hsq t)
    refine ⟨c, hc, fun i j => ?_⟩
    have hdiag (k : Fin 3) : π.mulVec (s₂.x t) k * π.mulVec (s₂.y t) k =
        (sq c * γ.mulVec (s₁.x t) k) ^ 2 := by
      have h1 := congrFun (hΓ (Pi.single t 1)) k
      rw [diagSig_single] at h1
      change Γ _ k = (π * s₂.combSig (Pi.single t 1) * π.transpose) k k at h1
      rw [combSig_single, hΓm] at h1
      have e1 : (π * s₂.dyad t * π.transpose) k k = π.mulVec (s₂.x t) k * π.mulVec (s₂.y t) k :=
        congr_dyad_apply π _ _ k k
      rw [← e1, ← h1, mul_pow, hsq2]
      simp only [Matrix.mulVec, dotProduct, dyad, hc, Pi.smul_apply, smul_eq_mul]
      rw [sum_pow_char 2 Finset.univ, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by simp only [γ, mul_pow, hsq2]; ring
    have := prop_dyad_eq (hprop t) hdiag i j
    rw [this]
    have hc' := hsq2 c
    linear_combination (γ.mulVec (s₁.x t) i * γ.mulVec (s₁.x t) j) * hc'
  choose c hc hcF using hF2
  obtain ⟨v, rfl⟩ := s₁.onto A hA'
  rw [← hA, s₂.A_eq_sum, s₁.A_eq_sum]
  ext i j
  change (π * (∑ t, dot (s₂.α t) v • s₂.dyad t) * π.transpose) i j =
    (γ * (∑ t, dot (s₁.α t) v • s₁.dyad t) * γ.transpose) i j
  have e2 (t : Fin 10) : (π * s₂.dyad t * π.transpose) i j =
      π.mulVec (s₂.x t) i * π.mulVec (s₂.y t) j := congr_dyad_apply π _ _ i j
  have e3 (t : Fin 10) : (γ * s₁.dyad t * γ.transpose) i j =
      c t * (γ.mulVec (s₁.x t) i * γ.mulVec (s₁.x t) j) := by
    rw [show s₁.dyad t = dyadMatrix (s₁.x t) (s₁.y t) from rfl, congr_dyad_apply, hc,
      Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    ring
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro t _
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.smul_apply, smul_eq_mul, smul_eq_mul, e2, e3, hα, hcF]

/-- A side of square type cannot be paired by Hodge duality with another side. -/
theorem square_pair_false [CharP F 2] [IsAlgClosed F] (hα : ∀ t, s₂.α t = s₁.α t)
    (hA : ∀ v, s₂.A v = hodgeAlt (s₁.A v)) (hind₁ : LinearIndependent F s₁.dyad)
    (hind₂ : LinearIndependent F s₂.dyad) (hx₁ : ∀ t, s₁.x t ≠ 0) (hy₁ : ∀ t, s₁.y t ≠ 0)
    (hx₂ : ∀ t, s₂.x t ≠ 0) (hy₂ : ∀ t, s₂.y t ≠ 0) (hsq : ∀ t, polarPart (s₁.dyad t) = 0) :
    False := by
  classical
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  obtain ⟨a, ha0, haP⟩ := square_partner_common s₁ s₂ hα hA hind₁ hind₂ hx₁ hy₁ hx₂ hy₂ hsq
  obtain ⟨Z, hZ, hZa⟩ := exists_matrix_first_standard ha0
  have hconc : ∀ t, PairIndependent ((s₂.congr Z hZ).x t) ((s₂.congr Z hZ).y t) →
      (Pi.single 0 1 : Vec 4 F) ∈ Submodule.span F {(s₂.congr Z hZ).x t, (s₂.congr Z hZ).y t} := by
    intro t ht
    obtain ⟨α, β, hαβ⟩ := Submodule.mem_span_pair.mp (haP t (pairIndependent_of_mulVec ht (hx₂ t)))
    refine Submodule.mem_span_pair.mpr ⟨α, β, ?_⟩
    rw [← hZa, ← hαβ]
    change α • Z.mulVec (s₂.x t) + β • Z.mulVec (s₂.y t) = Z.mulVec (α • s₂.x t + β • s₂.y t)
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  obtain ⟨γ, hγ⟩ := square_pair_projection s₁ s₂ hα hA hind₁ hx₁ hy₁ hx₂ hsq Z hZ hconc
  -- a nonzero kernel vector of γ
  obtain ⟨b, hb0, hγb⟩ : ∃ b : Vec 4 F, b ≠ 0 ∧ γ.mulVec b = 0 := by
    have hk : LinearMap.ker γ.mulVecLin ≠ ⊥ := by
      intro hbot
      have h := LinearMap.finrank_range_add_finrank_ker γ.mulVecLin
      rw [hbot, finrank_bot] at h
      have : finrank F (LinearMap.range γ.mulVecLin) ≤ 3 :=
        (Submodule.finrank_le _).trans (by simp)
      simp at h
      omega
    obtain ⟨b, hb, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
    exact ⟨b, hb0, hb⟩
  have hd := (Matrix.isUnit_iff_isUnit_det Z).mp hZ
  -- each Hodge dual of `b ∧ w` has the common factor `a`
  have hfac (w : Vec 4 F) : ∃ z : Vec 4 F,
      hodgeAlt (polarPart (dyadMatrix b w)) = polarPart (dyadMatrix a z) := by
    let Y := Z * hodgeAlt (polarPart (dyadMatrix b w)) * Z.transpose
    have hYalt : IsAltMatrix Y := isAlt_congr Z (hodgeAlt_isAlt _)
    have hblock : ∀ i j : Fin 3, Y i.succ j.succ = 0 := by
      intro i j
      have := congrFun (congrFun (hγ _ (polarPart_dyadMatrix_isAlt b w)) i) j
      change Y i.succ j.succ = _ at this
      rw [this]
      change (γ * polarPart (dyadMatrix b w) * γ.transpose) i j = 0
      rw [congr_polar_apply, hγb]
      simp
    let y : Vec 4 F := fun k => Y 0 k
    have hY : Y = polarPart (dyadMatrix (Pi.single 0 1) y) := by
      apply alt_ext hYalt (polarPart_dyadMatrix_isAlt _ _) <;>
        simp [polarPart_dyadMatrix, y]
      · exact hblock 0 1
      · exact hblock 0 2
      · exact hblock 1 2
    refine ⟨Z⁻¹.mulVec y, ?_⟩
    have hZinv : Z⁻¹.mulVec (Pi.single 0 1) = a := by
      rw [← hZa, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hd, Matrix.one_mulVec]
    have : hodgeAlt (polarPart (dyadMatrix b w)) = Z⁻¹ * Y * Z⁻¹.transpose := by
      simp only [Y]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hd, Matrix.one_mul,
        Matrix.mul_assoc, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hd, Matrix.transpose_one,
        Matrix.mul_one]
    rw [this, hY, ← polarPart_congr, ← dyadMatrix_congr, hZinv]
  choose z hz using hfac
  have hzb (w : Vec 4 F) : dot (z w) b • a + dot a b • z w = 0 := by
    rw [← dot_mulVec_polarPart, ← hz]
    exact hodgeAlt_wedge_mulVec b w
  have hwedge_inj (u : Vec 4 F) (hu : hodgeAlt (polarPart (dyadMatrix b u)) = 0) :
      ∃ c : F, u = c • b := by
    have : polarPart (dyadMatrix b u) = 0 := by
      rw [← hodgeAlt_hodgeAlt (polarPart_dyadMatrix_isAlt b u), hu]
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    exact proportional_of_polarPart_eq_zero hb0 this
  by_cases hab : dot a b = 0
  · -- all `z w` lie in the hyperplane orthogonal to `b`
    have hzb' (w : Vec 4 F) : dot (z w) b = 0 := by
      have := hzb w
      rw [hab, zero_smul, add_zero] at this
      exact (smul_eq_zero.mp this).resolve_right ha0
    obtain ⟨m, hm⟩ : ∃ m, b m ≠ 0 := by by_contra! h0; exact hb0 (funext h0)
    let w : Fin 3 → Vec 4 F := fun k => Pi.single (m.succAbove k) 1
    let v : Fin 4 → Vec 4 F := Fin.cons a fun k => z (w k)
    have hdep : ¬ LinearIndependent F v := by
      intro hli
      have htop : Submodule.span F (Set.range v) = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        rw [finrank_span_eq_card hli]; simp
      apply hb0
      funext i
      have hmem : (Pi.single i 1 : Vec 4 F) ∈ Submodule.span F (Set.range v) := by
        rw [htop]; exact Submodule.mem_top
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hmem
      have : dot (Pi.single i 1 : Vec 4 F) b = 0 := by
        rw [← hc]
        simp only [dot, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_eq_zero
        intro k _
        have hk : dot (v k) b = 0 := by
          refine Fin.cases ?_ (fun k => ?_) k
          · exact hab
          · exact hzb' _
        rw [show (∑ x, c k * v k x * b x) = c k * dot (v k) b by
          simp only [dot, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring, hk,
          mul_zero]
      simpa [dot, Pi.single_apply] using this
    obtain ⟨c, hc, k₀, hk₀⟩ := Fintype.not_linearIndependent_iff.mp hdep
    rw [Fin.sum_univ_succ] at hc
    simp only [v, Fin.cons_zero, Fin.cons_succ] at hc
    have hsumz : ∑ k : Fin 3, c k.succ • z (w k) = -(c 0 • a) := eq_neg_of_add_eq_zero_right hc
    have hpol : ∑ k : Fin 3, c k.succ • hodgeAlt (polarPart (dyadMatrix b (w k))) = 0 := by
      simp only [hz]
      rw [← polarPart_dyad_sum_right, hsumz, ← neg_smul]
      exact polarPart_dyad_smul_self a _
    have hhodge : hodgeAlt (polarPart (dyadMatrix b (∑ k : Fin 3, c k.succ • w k))) = 0 := by
      rw [polarPart_dyad_sum_right]
      change hodgeLin (∑ k : Fin 3, c k.succ • polarPart (dyadMatrix b (w k))) = 0
      rw [map_sum]
      simp only [map_smul]
      exact hpol
    obtain ⟨l, hl⟩ := hwedge_inj _ hhodge
    have hl0 : l = 0 := by
      have := congrFun hl m
      have hne : ∀ x : Fin 3, ¬ (m = m.succAbove x) := fun x h => Fin.succAbove_ne m x h.symm
      simp only [w, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, hne,
        ite_false, mul_zero, Finset.sum_const_zero] at this
      exact (mul_eq_zero.mp this.symm).resolve_right hm
    rw [hl0, zero_smul] at hl
    have hcs (k : Fin 3) : c k.succ = 0 := by
      have := congrFun hl (m.succAbove k)
      simp only [w, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite,
        mul_one, mul_zero, Fin.succAbove_right_inj, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true, Pi.zero_apply] at this
      simpa [Finset.sum_ite_eq] using this
    have hc0 : c 0 = 0 := by
      have : c 0 • a = 0 := by
        rw [← neg_eq_zero, ← hsumz]
        simp [hcs]
      exact (smul_eq_zero.mp this).resolve_right ha0
    apply hk₀
    refine Fin.cases hc0 (fun k => hcs k) k₀
  · obtain ⟨m, hm⟩ := exists_pairIndependent_right hb0
    have hz0 : hodgeAlt (polarPart (dyadMatrix b m)) = 0 := by
      rw [hz]
      have hzm : z m = (-((dot a b)⁻¹ * dot (z m) b)) • a := by
        have e : dot a b • z m = -(dot (z m) b • a) := eq_neg_of_add_eq_zero_right (hzb m)
        calc z m = (dot a b)⁻¹ • (dot a b • z m) := by rw [smul_smul, inv_mul_cancel₀ hab, one_smul]
          _ = _ := by rw [e, smul_neg, smul_smul, neg_smul]
      rw [hzm]
      exact polarPart_dyad_smul_self a _
    obtain ⟨l, hl⟩ := hwedge_inj m hz0
    exact hm.not_proportional l hl

end RegularSide

/-- Stage one: neither side of a canonical regular ten-label flat is of square type. -/
theorem regularTenFlat_no_square_side [CharP F 2] [IsAlgClosed F] : RegularTenFlatNoSquareSide F := by
  intro d T h
  let P := regularTenFlatPairedData h
  have hfac := regularTenFlat_factors_ne_zero h
  have hxp : ∀ t, P.plusSide.x t ≠ 0 := fun t => (hfac t).1
  have hyp : ∀ t, P.plusSide.y t ≠ 0 := fun t => (hfac t).2.1
  have hxm : ∀ t, P.minusSide.x t ≠ 0 := fun t => (hfac t).2.2.1
  have hym : ∀ t, P.minusSide.y t ≠ 0 := fun t => (hfac t).2.2.2
  have hip := P.plusSide.dyad_linearIndependent hxp hyp
  have him := P.minusSide.dyad_linearIndependent hxm hym
  exact ⟨fun hsq => RegularSide.square_pair_false P.plusSide P.minusSide (fun t => rfl)
      (fun v => zornAltMinus_eq_hodge v) hip him hxp hyp hxm hym hsq,
    fun hsq => RegularSide.square_pair_false P.minusSide P.plusSide (fun t => rfl)
      (fun v => zornAltPlus_eq_hodge v) him hip hxm hym hxp hyp hsq⟩

end OctonionRank
