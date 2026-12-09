import OctonionRank.LowerBound.RegularTenFlatHodge

/-! Setup for excluding a side of square type. Let `s₁` be a side whose labels are all
squares and `s₂` the side paired with it by Hodge duality. Combinations of the `s₁`-dyads with
zero diagonal are alternating. Hence every linear function of the `s₂`-dyads that vanishes on
Hodge duals of alternating matrices factors through the diagonals of the `s₁`-dyads. -/

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

namespace RegularSide

/-- Diagonal of a combination of dyads. -/
def diagSig (s : RegularSide F) : (Fin 10 → F) →ₗ[F] (Fin 4 → F) where
  toFun σ i := ∑ t, σ t * s.dyad t i i
  map_add' σ τ := by funext i; simp [add_mul, Finset.sum_add_distrib]
  map_smul' c σ := by funext i; simp [Finset.mul_sum, mul_assoc]

/-- Combination of dyads. -/
def combSig (s : RegularSide F) : (Fin 10 → F) →ₗ[F] Matrix (Fin 4) (Fin 4) F where
  toFun σ := ∑ t, σ t • s.dyad t
  map_add' σ τ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c σ := by simp [Finset.smul_sum, smul_smul]

variable (s₁ s₂ : RegularSide F)

/-- A combination of square dyads with zero diagonal is alternating, and the corresponding
combination of the paired dyads is its Hodge dual. -/
theorem square_comb_hodge [CharP F 2] (hα : ∀ t, s₂.α t = s₁.α t)
    (hA : ∀ v, s₂.A v = hodgeAlt (s₁.A v)) (hind₁ : LinearIndependent F s₁.dyad)
    (hsq : ∀ t, polarPart (s₁.dyad t) = 0) (σ : Fin 10 → F) (hσ : s₁.diagSig σ = 0) :
    IsAltMatrix (s₁.combSig σ) ∧ s₂.combSig σ = hodgeAlt (s₁.combSig σ) := by
  have hsym : ∀ i j, s₁.combSig σ i j = s₁.combSig σ j i := by
    intro i j
    simp only [combSig, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul]
    apply Finset.sum_congr rfl
    intro t _
    have h : s₁.dyad t i j + s₁.dyad t j i = 0 := congrFun (congrFun (hsq t) i) j
    rw [CharTwo.add_eq_zero.mp h]
  have halt : IsAltMatrix (s₁.combSig σ) := ⟨fun i => congrFun hσ i, hsym⟩
  refine ⟨halt, ?_⟩
  obtain ⟨v, hv⟩ := s₁.onto _ halt
  have hcoef : ∀ t, dot (s₁.α t) v = σ t := by
    rw [s₁.A_eq_sum] at hv
    have h := Fintype.linearIndependent_iff.mp hind₁ (fun t => dot (s₁.α t) v - σ t) (by
      simp only [sub_smul, Finset.sum_sub_distrib, hv]
      change s₁.combSig σ - s₁.combSig σ = 0
      rw [sub_self])
    intro t; exact sub_eq_zero.mp (h t)
  rw [← hv, ← hA, s₂.A_eq_sum]
  simp only [combSig, LinearMap.coe_mk, AddHom.coe_mk, hα, hcoef]

theorem combSig_single (s : RegularSide F) (t : Fin 10) : s.combSig (Pi.single t 1) = s.dyad t := by
  simp [combSig, Pi.single_apply]

theorem diagSig_single (s : RegularSide F) (t : Fin 10) :
    s.diagSig (Pi.single t 1) = fun i => s.dyad t i i := by
  funext i; simp [diagSig, Pi.single_apply]

/-- The diagonals of square dyads span `F⁴`. -/
theorem diagSig_surjective [CharP F 2] [IsAlgClosed F] (hx₁ : ∀ t, s₁.x t ≠ 0)
    (hy₁ : ∀ t, s₁.y t ≠ 0) (hsq : ∀ t, polarPart (s₁.dyad t) = 0) : Function.Surjective s₁.diagSig := by
  rw [← LinearMap.range_eq_top]
  by_contra hne
  have hlt : finrank F (LinearMap.range s₁.diagSig) < 4 := by
    have hle : finrank F (LinearMap.range s₁.diagSig) ≤ 4 :=
      (Submodule.finrank_le _).trans (by simp)
    have hne4 : finrank F (LinearMap.range s₁.diagSig) ≠ 4 := by
      intro h4
      apply hne
      apply Submodule.eq_top_of_finrank_eq
      rw [h4]; simp
    omega
  obtain ⟨ν, hν, hνz⟩ := exists_dot_orthogonal _ hlt
  have hx0 (t : Fin 10) : dot (vecSqrt ν) (s₁.x t) = 0 := by
    obtain ⟨c, hc⟩ := proportional_of_polarPart_eq_zero (hx₁ t) (hsq t)
    have hc0 : c ≠ 0 := by rintro rfl; exact hy₁ t (by rw [hc, zero_smul])
    have h := hνz _ (LinearMap.mem_range_self s₁.diagSig (Pi.single t 1))
    rw [diagSig_single] at h
    have h2 : c * dot (vecSqrt ν) (s₁.x t) ^ 2 = 0 := by
      rw [dot_vecSqrt_sq, Finset.mul_sum, ← h]
      simp only [dot, dyad, hc, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    exact pow_eq_zero_iff (by norm_num) |>.mp ((mul_eq_zero.mp h2).resolve_left hc0)
  obtain ⟨m, hm⟩ := exists_pairIndependent_right (vecSqrt_ne_zero hν)
  apply s₁.cross_pair_false hm
  intro t
  rw [hx0 t, zero_mul]

/-- Polarization of the Pfaffian. -/
def pfPolar (M N : Matrix (Fin 4) (Fin 4) F) : F :=
  M 0 1 * N 2 3 + M 2 3 * N 0 1 + M 0 2 * N 1 3 + M 1 3 * N 0 2 + M 0 3 * N 1 2 + M 1 2 * N 0 3

theorem altPf_sum_four (d : Fin 4 → F) (L : Fin 4 → Matrix (Fin 4) (Fin 4) F) :
    altPf (∑ i, d i • L i) = d 0 ^ 2 * altPf (L 0) + d 1 ^ 2 * altPf (L 1) +
      d 2 ^ 2 * altPf (L 2) + d 3 ^ 2 * altPf (L 3) +
      d 0 * d 1 * pfPolar (L 0) (L 1) + d 0 * d 2 * pfPolar (L 0) (L 2) +
      d 0 * d 3 * pfPolar (L 0) (L 3) + d 1 * d 2 * pfPolar (L 1) (L 2) +
      d 1 * d 3 * pfPolar (L 1) (L 3) + d 2 * d 3 * pfPolar (L 2) (L 3) := by
  simp only [altPf, pfPolar, Fin.sum_univ_four, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- If the Pfaffian of a linear family of matrices vanishes at the diagonals of the square
dyads, it vanishes identically. -/
theorem altPf_comp_eq_zero [CharP F 2] [IsAlgClosed F] (hx₁ : ∀ t, s₁.x t ≠ 0)
    (hy₁ : ∀ t, s₁.y t ≠ 0) (hsq : ∀ t, polarPart (s₁.dyad t) = 0)
    (Λ : (Fin 4 → F) →ₗ[F] Matrix (Fin 4) (Fin 4) F)
    (hvan : ∀ t, altPf (Λ (fun i => s₁.dyad t i i)) = 0) (d : Fin 4 → F) : altPf (Λ d) = 0 := by
  classical
  have : ExpChar F 2 := ExpChar.prime Nat.prime_two
  let L : Fin 4 → Matrix (Fin 4) (Fin 4) F := fun i => Λ (Pi.single i 1)
  have hΛ (e : Fin 4 → F) : Λ e = ∑ i, e i • L i := by
    conv_lhs => rw [show e = ∑ i, e i • (Pi.single i 1 : Fin 4 → F) by
      funext j; simp [Finset.sum_apply, Pi.single_apply]]
    simp [map_sum, map_smul, L]
  let sq : F → F := fun z => Classical.choose (IsAlgClosed.exists_pow_nat_eq z (by norm_num : 0 < 2))
  have hsq2 (z : F) : sq z ^ 2 = z :=
    Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq z (by norm_num : 0 < 2))
  let r00 := sq (altPf (L 0)); let r11 := sq (altPf (L 1))
  let r22 := sq (altPf (L 2)); let r33 := sq (altPf (L 3))
  let r01 := sq (pfPolar (L 0) (L 1)); let r02 := sq (pfPolar (L 0) (L 2))
  let r03 := sq (pfPolar (L 0) (L 3)); let r12 := sq (pfPolar (L 1) (L 2))
  let r13 := sq (pfPolar (L 1) (L 3)); let r23 := sq (pfPolar (L 2) (L 3))
  let φ : Matrix (Fin 4) (Fin 4) F →ₗ[F] F :=
    { toFun := fun M => r00 * M 0 0 + r11 * M 1 1 + r22 * M 2 2 + r33 * M 3 3 + r01 * M 0 1 +
        r02 * M 0 2 + r03 * M 0 3 + r12 * M 1 2 + r13 * M 1 3 + r23 * M 2 3
      map_add' := fun M N => by simp only [Matrix.add_apply]; ring
      map_smul' := fun c M => by simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hφdyad (t : Fin 10) : φ (s₁.dyad t) = 0 := by
    obtain ⟨c, hc⟩ := proportional_of_polarPart_eq_zero (hx₁ t) (hsq t)
    have hc0 : c ≠ 0 := by rintro rfl; exact hy₁ t (by rw [hc, zero_smul])
    have hv := hvan t
    rw [hΛ, altPf_sum_four] at hv
    set x := s₁.x t
    have hS : (c * (r00 * x 0 ^ 2 + r11 * x 1 ^ 2 + r22 * x 2 ^ 2 + r33 * x 3 ^ 2 +
        r01 * x 0 * x 1 + r02 * x 0 * x 2 + r03 * x 0 * x 3 + r12 * x 1 * x 2 +
        r13 * x 1 * x 3 + r23 * x 2 * x 3)) ^ 2 = 0 := by
      rw [← hv]
      simp only [dyad, hc, Pi.smul_apply, smul_eq_mul, mul_pow, CharTwo.add_sq, hsq2, r00, r11,
        r22, r33, r01, r02, r03, r12, r13, r23]
      ring
    have hS0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hS
    change r00 * s₁.dyad t 0 0 + r11 * s₁.dyad t 1 1 + r22 * s₁.dyad t 2 2 + r33 * s₁.dyad t 3 3 +
      r01 * s₁.dyad t 0 1 + r02 * s₁.dyad t 0 2 + r03 * s₁.dyad t 0 3 + r12 * s₁.dyad t 1 2 +
      r13 * s₁.dyad t 1 3 + r23 * s₁.dyad t 2 3 = 0
    simp only [dyad, hc, Pi.smul_apply, smul_eq_mul]
    linear_combination hS0
  have hφalt : ∀ M, IsAltMatrix M → φ M = 0 := by
    intro M hM
    obtain ⟨v, rfl⟩ := s₁.onto M hM
    rw [s₁.functional_A]
    exact Finset.sum_eq_zero fun t _ => by rw [hφdyad t, mul_zero]
  have hoff (i j : Fin 4) (hij : i < j) :
      φ (RegularSide.polarPart (dyadMatrix (Pi.single i 1) (Pi.single j 1))) = 0 :=
    hφalt _ (polarPart_dyadMatrix_isAlt _ _)
  have e01 := hoff 0 1 (by decide); have e02 := hoff 0 2 (by decide)
  have e03 := hoff 0 3 (by decide); have e12 := hoff 1 2 (by decide)
  have e13 := hoff 1 3 (by decide); have e23 := hoff 2 3 (by decide)
  simp [φ, polarPart_dyadMatrix, Pi.single_apply] at e01 e02 e03 e12 e13 e23
  have hφform (t : Fin 10) : φ (s₁.dyad t) = r00 * s₁.dyad t 0 0 + r11 * s₁.dyad t 1 1 +
      r22 * s₁.dyad t 2 2 + r33 * s₁.dyad t 3 3 := by
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, e01, e02, e03, e12, e13, e23, zero_mul, add_zero]
  have hdiag : ∀ e : Fin 4 → F, r00 * e 0 + r11 * e 1 + r22 * e 2 + r33 * e 3 = 0 := by
    intro e
    obtain ⟨σ, rfl⟩ := s₁.diagSig_surjective hx₁ hy₁ hsq e
    simp only [diagSig, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro t _
    have := hφdyad t
    rw [hφform t] at this
    linear_combination σ t * this
  have z00 : r00 = 0 := by simpa using hdiag (Pi.single 0 1)
  have z11 : r11 = 0 := by simpa using hdiag (Pi.single 1 1)
  have z22 : r22 = 0 := by simpa using hdiag (Pi.single 2 1)
  have z33 : r33 = 0 := by simpa using hdiag (Pi.single 3 1)
  rw [hΛ, altPf_sum_four]
  rw [← hsq2 (altPf (L 0)), ← hsq2 (altPf (L 1)), ← hsq2 (altPf (L 2)), ← hsq2 (altPf (L 3)),
    ← hsq2 (pfPolar (L 0) (L 1)), ← hsq2 (pfPolar (L 0) (L 2)), ← hsq2 (pfPolar (L 0) (L 3)),
    ← hsq2 (pfPolar (L 1) (L 2)), ← hsq2 (pfPolar (L 1) (L 3)), ← hsq2 (pfPolar (L 2) (L 3))]
  change d 0 ^ 2 * r00 ^ 2 + d 1 ^ 2 * r11 ^ 2 + d 2 ^ 2 * r22 ^ 2 + d 3 ^ 2 * r33 ^ 2 +
    d 0 * d 1 * r01 ^ 2 + d 0 * d 2 * r02 ^ 2 + d 0 * d 3 * r03 ^ 2 + d 1 * d 2 * r12 ^ 2 +
    d 1 * d 3 * r13 ^ 2 + d 2 * d 3 * r23 ^ 2 = 0
  rw [z00, z11, z22, z33, e01, e02, e03, e12, e13, e23]
  ring

/-- The polar parts of the side paired with a square side are linear in the diagonals of
the square dyads, and the paired side has a common factor vector. -/
theorem square_partner_common [CharP F 2] [IsAlgClosed F] (hα : ∀ t, s₂.α t = s₁.α t)
    (hA : ∀ v, s₂.A v = hodgeAlt (s₁.A v)) (hind₁ : LinearIndependent F s₁.dyad)
    (hind₂ : LinearIndependent F s₂.dyad) (hx₁ : ∀ t, s₁.x t ≠ 0) (hy₁ : ∀ t, s₁.y t ≠ 0)
    (hx₂ : ∀ t, s₂.x t ≠ 0) (hy₂ : ∀ t, s₂.y t ≠ 0) (hsq : ∀ t, polarPart (s₁.dyad t) = 0) :
    ∃ a : Vec 4 F, a ≠ 0 ∧
      ∀ t, PairIndependent (s₂.x t) (s₂.y t) → a ∈ Submodule.span F {s₂.x t, s₂.y t} := by
  obtain ⟨Λ, hΛ⟩ := exists_factor_through s₁.diagSig (polarPart.comp s₂.combSig)
    (s₁.diagSig_surjective hx₁ hy₁ hsq) (fun σ hσ => by
      obtain ⟨halt, h⟩ := square_comb_hodge s₁ s₂ hα hA hind₁ hsq σ hσ
      simp only [LinearMap.comp_apply, h]
      exact polarPart_alt (hodgeAlt_isAlt _))
  have hΛt (t : Fin 10) : polarPart (s₂.dyad t) = Λ (fun i => s₁.dyad t i i) := by
    have := hΛ (Pi.single t 1)
    rw [diagSig_single, LinearMap.comp_apply, combSig_single] at this
    exact this.symm
  have hpf : ∀ d, altPf (Λ d) = 0 := s₁.altPf_comp_eq_zero hx₁ hy₁ hsq Λ (fun t => by
    rw [← hΛt]; exact altPf_polarPart_dyad _ _)
  rcases s₂.polar_classification hind₂ hx₂ hy₂ with hm | hm | hm
  · refine ⟨Pi.single 0 1, by simp [funext_iff, Pi.single_apply], fun t ht => ?_⟩
    exact absurd (hm t) (polarPart_ne_zero_of_pairIndependent ht)
  · exact hm.2
  · exfalso
    apply hm.2 0 0
    intro M hM
    simp only [LinearMap.zero_apply, mul_zero]
    have hle : s₂.polarSpan ≤ LinearMap.range Λ := by
      rw [polarSpan, Submodule.span_le]
      rintro _ ⟨t, rfl⟩
      exact ⟨_, (hΛt t).symm⟩
    obtain ⟨d, rfl⟩ := hle hM
    exact hpf d

end RegularSide

end OctonionRank
