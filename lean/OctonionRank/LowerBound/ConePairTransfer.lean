import OctonionRank.LowerBound.PairedQuadricConeChart

/-! Transport of functionals across a Hodge pairing of two sides, and the block structure of
the pairing matrix forced by two invariant functionals. -/

namespace OctonionRank

open Module Matrix RegularSide

variable {F : Type*} [Field F]

/-- The alternating matrix with given upper entries. -/
def altOf (m01 m02 m03 m12 m13 m23 : F) : Matrix (Fin 4) (Fin 4) F :=
  !![0, m01, m02, m03; m01, 0, m12, m13; m02, m12, 0, m23; m03, m13, m23, 0]

theorem altOf_isAlt (m01 m02 m03 m12 m13 m23 : F) :
    IsAltMatrix (altOf m01 m02 m03 m12 m13 m23) :=
  ⟨fun i => by fin_cases i <;> rfl, fun i j => by fin_cases i <;> fin_cases j <;> rfl⟩

namespace RegularSide

variable {s₁ s₂ : RegularSide F}

/-- A relation between the dyads of two Hodge-paired sides transfers to the pairing on the
alternating matrices. -/
theorem pair_transfer {Y : Matrix (Fin 4) (Fin 4) F} {c : F} (hα : ∀ t, s₂.α t = s₁.α t)
    (hA : ∀ v, s₂.A v = hodgePsi Y c (s₁.A v)) {X : Type*} [AddCommGroup X] [Module F X]
    (g₁ g₂ : Matrix (Fin 4) (Fin 4) F →ₗ[F] X) (h : ∀ t, g₂ (s₂.dyad t) = g₁ (s₁.dyad t))
    (M : Matrix (Fin 4) (Fin 4) F) (hM : IsAltMatrix M) : g₂ (hodgePsi Y c M) = g₁ M := by
  obtain ⟨v, rfl⟩ := s₁.onto M hM
  rw [← hA v, s₂.A_eq_sum, s₁.A_eq_sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun t _ => by rw [map_smul, map_smul, h t, hα t]

/-- Conversely, functionals compatible with the pairing differ on the dyads by a function of
the polar parts of the first side. -/
theorem pair_factor [CharP F 2] {Y : Matrix (Fin 4) (Fin 4) F} {c : F}
    (hα : ∀ t, s₂.α t = s₁.α t) (hA : ∀ v, s₂.A v = hodgePsi Y c (s₁.A v))
    (hind₁ : LinearIndependent F s₁.dyad) (h4 : finrank F s₁.polarSpan = 4)
    {X : Type*} [AddCommGroup X] [Module F X] (g₁ g₂ : Matrix (Fin 4) (Fin 4) F →ₗ[F] X)
    (hg : ∀ M, IsAltMatrix M → g₂ (hodgePsi Y c M) = g₁ M) :
    ∃ K : Matrix (Fin 4) (Fin 4) F →ₗ[F] X, ∀ t,
      g₂ (s₂.dyad t) = g₁ (s₁.dyad t) + K (polarPart (s₁.dyad t)) := by
  obtain ⟨h, hh⟩ := exists_factor_of_ker_le (polarPart.comp s₁.combSig)
    (g₂.comp s₂.combSig - g₁.comp s₁.combSig)
    (fun σ hσ => by
      have halt := s₁.alt_of_polar_zero_four hind₁ h4 (s₁.combSig_mem_dyadSpan σ) hσ
      obtain ⟨v, hv⟩ := s₁.exists_coef_of_alt hind₁ σ halt
      have e2 : s₂.combSig σ = s₂.A v := by
        rw [s₂.A_eq_sum]; simp only [combSig, LinearMap.coe_mk, AddHom.coe_mk, hα, hv]
      have e1 : s₁.combSig σ = s₁.A v := by
        rw [s₁.A_eq_sum]; simp only [combSig, LinearMap.coe_mk, AddHom.coe_mk, hv]
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, e2, e1, hA v]
      rw [hg _ (s₁.alt v), sub_self])
  refine ⟨h, fun t => ?_⟩
  have := hh (Pi.single t 1)
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, combSig_single] at this
  rw [this]; abel

end RegularSide

/-- Two entry combinations of the pairing applied to an alternating matrix. -/
theorem hodgePsi_altOf_23 (Y : Matrix (Fin 4) (Fin 4) F) (c m01 m02 m03 m12 m13 m23 : F) :
    hodgePsi Y c (altOf m01 m02 m03 m12 m13 m23) 2 3 =
      c * (m23 * (Y 2 0 * Y 3 1 + Y 2 1 * Y 3 0) + m13 * (Y 2 0 * Y 3 2 + Y 2 2 * Y 3 0) +
        m12 * (Y 2 0 * Y 3 3 + Y 2 3 * Y 3 0) + m03 * (Y 2 1 * Y 3 2 + Y 2 2 * Y 3 1) +
        m02 * (Y 2 1 * Y 3 3 + Y 2 3 * Y 3 1) + m01 * (Y 2 2 * Y 3 3 + Y 2 3 * Y 3 2)) := by
  rw [hodgePsi, Matrix.smul_apply, smul_eq_mul]
  congr 1
  simp [Matrix.mul_apply, Fin.sum_univ_four, hodgeAlt, altOf]
  ring

theorem hodgePsi_altOf_mixed (Y : Matrix (Fin 4) (Fin 4) F) (c m01 m02 m03 m12 m13 m23 : F) :
    hodgePsi Y c (altOf m01 m02 m03 m12 m13 m23) 0 2 +
      hodgePsi Y c (altOf m01 m02 m03 m12 m13 m23) 1 3 =
      c * (m23 * (Y 0 0 * Y 2 1 + Y 0 1 * Y 2 0 + Y 1 0 * Y 3 1 + Y 1 1 * Y 3 0) +
        m13 * (Y 0 0 * Y 2 2 + Y 0 2 * Y 2 0 + Y 1 0 * Y 3 2 + Y 1 2 * Y 3 0) +
        m12 * (Y 0 0 * Y 2 3 + Y 0 3 * Y 2 0 + Y 1 0 * Y 3 3 + Y 1 3 * Y 3 0) +
        m03 * (Y 0 1 * Y 2 2 + Y 0 2 * Y 2 1 + Y 1 1 * Y 3 2 + Y 1 2 * Y 3 1) +
        m02 * (Y 0 1 * Y 2 3 + Y 0 3 * Y 2 1 + Y 1 1 * Y 3 3 + Y 1 3 * Y 3 1) +
        m01 * (Y 0 2 * Y 2 3 + Y 0 3 * Y 2 2 + Y 1 2 * Y 3 3 + Y 1 3 * Y 3 2)) := by
  simp [hodgePsi, Matrix.mul_apply, Fin.sum_univ_four, hodgeAlt, altOf]
  ring

/-- The block structure of a pairing matrix for which the entry `(2,3)` and the sum of the
entries `(0,2)` and `(1,3)` are invariant. -/
theorem pairing_block [CharP F 2] (Y : Matrix (Fin 4) (Fin 4) F) (c : F)
    (h23 : ∀ M, IsAltMatrix M → hodgePsi Y c M 2 3 = M 2 3)
    (h02 : ∀ M, IsAltMatrix M → hodgePsi Y c M 0 2 + hodgePsi Y c M 1 3 = M 0 2 + M 1 3) :
    Y 2 2 = 0 ∧ Y 2 3 = 0 ∧ Y 3 2 = 0 ∧ Y 3 3 = 0 ∧ Y 2 0 = Y 1 3 ∧ Y 2 1 = Y 1 2 ∧
      Y 3 0 = Y 0 3 ∧ Y 3 1 = Y 0 2 ∧ c * (Y 0 2 * Y 1 3 + Y 0 3 * Y 1 2) = 1 := by
  have e23 : ∀ m01 m02 m03 m12 m13 m23 : F, _ := fun m01 m02 m03 m12 m13 m23 =>
    (hodgePsi_altOf_23 Y c m01 m02 m03 m12 m13 m23).symm.trans
      (h23 _ (altOf_isAlt m01 m02 m03 m12 m13 m23))
  have e02 : ∀ m01 m02 m03 m12 m13 m23 : F, _ := fun m01 m02 m03 m12 m13 m23 =>
    (hodgePsi_altOf_mixed Y c m01 m02 m03 m12 m13 m23).symm.trans
      (h02 _ (altOf_isAlt m01 m02 m03 m12 m13 m23))
  simp only [altOf, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons, Matrix.empty_val', Matrix.cons_val_fin_one] at e23 e02
  have p01 := e23 0 0 0 0 0 1
  have p02 := e23 0 0 0 0 1 0
  have p03 := e23 0 0 0 1 0 0
  have p12 := e23 0 0 1 0 0 0
  have p13 := e23 0 1 0 0 0 0
  have p23 := e23 1 0 0 0 0 0
  simp only [zero_mul, add_zero, zero_add, one_mul] at p01 p02 p03 p12 p13 p23
  have hc : c ≠ 0 := by rintro rfl; simp at p01
  have q02 : Y 2 0 * Y 3 2 + Y 2 2 * Y 3 0 = 0 := by
    have h : c * (Y 2 0 * Y 3 2 + Y 2 2 * Y 3 0) = 0 := by linear_combination p02
    exact (mul_eq_zero.mp h).resolve_left hc
  have q03 : Y 2 0 * Y 3 3 + Y 2 3 * Y 3 0 = 0 := by
    have h : c * (Y 2 0 * Y 3 3 + Y 2 3 * Y 3 0) = 0 := by linear_combination p03
    exact (mul_eq_zero.mp h).resolve_left hc
  have q12 : Y 2 1 * Y 3 2 + Y 2 2 * Y 3 1 = 0 := by
    have h : c * (Y 2 1 * Y 3 2 + Y 2 2 * Y 3 1) = 0 := by linear_combination p12
    exact (mul_eq_zero.mp h).resolve_left hc
  have q13 : Y 2 1 * Y 3 3 + Y 2 3 * Y 3 1 = 0 := by
    have h : c * (Y 2 1 * Y 3 3 + Y 2 3 * Y 3 1) = 0 := by linear_combination p13
    exact (mul_eq_zero.mp h).resolve_left hc
  have q01 : c * (Y 2 0 * Y 3 1 + Y 2 1 * Y 3 0) = 1 := by linear_combination p01
  have hπ : Y 2 0 * Y 3 1 + Y 2 1 * Y 3 0 ≠ 0 := by
    intro h; rw [h, mul_zero] at q01; exact zero_ne_one q01
  have y22 : Y 2 2 = 0 := by
    have : Y 2 2 * (Y 2 0 * Y 3 1 + Y 2 1 * Y 3 0) = 0 := by
      linear_combination (norm := char2_ring) Y 2 0 * q12 + Y 2 1 * q02
    exact (mul_eq_zero.mp this).resolve_right hπ
  have y23 : Y 2 3 = 0 := by
    have : Y 2 3 * (Y 2 0 * Y 3 1 + Y 2 1 * Y 3 0) = 0 := by
      linear_combination (norm := char2_ring) Y 2 0 * q13 + Y 2 1 * q03
    exact (mul_eq_zero.mp this).resolve_right hπ
  have y32 : Y 3 2 = 0 := by
    have : Y 3 2 * (Y 2 0 * Y 3 1 + Y 2 1 * Y 3 0) = 0 := by
      linear_combination (norm := char2_ring) Y 3 0 * q12 + Y 3 1 * q02
    exact (mul_eq_zero.mp this).resolve_right hπ
  have y33 : Y 3 3 = 0 := by
    have : Y 3 3 * (Y 2 0 * Y 3 1 + Y 2 1 * Y 3 0) = 0 := by
      linear_combination (norm := char2_ring) Y 3 0 * q13 + Y 3 1 * q03
    exact (mul_eq_zero.mp this).resolve_right hπ
  have r02 := e02 0 1 0 0 0 0
  have r13 := e02 0 0 0 0 1 0
  have r03 := e02 0 0 1 0 0 0
  have r12 := e02 0 0 0 1 0 0
  simp only [mul_zero, zero_mul, add_zero, zero_add, one_mul, y22, y23, y32, y33]
    at r02 r13 r03 r12
  have hd : c * (Y 0 2 * Y 1 3 + Y 0 3 * Y 1 2) = 1 := by
    linear_combination (norm := char2_ring)
      (Y 0 2 * Y 2 0 * c + Y 2 1 * Y 3 0 * c) * r02 + (Y 0 3 * Y 2 1 * c + Y 2 0 * Y 3 1 * c) * r13 +
      (Y 0 3 * Y 2 0 * c + Y 2 0 * Y 3 0 * c) * r03 + (Y 0 2 * Y 2 1 * c + Y 2 1 * Y 3 1 * c) * r12 +
      (Y 0 3 * Y 1 2 * c + Y 0 2 * Y 1 3 * c + Y 0 2 * Y 2 0 * c + Y 0 3 * Y 2 1 * c + 1) * q01
  refine ⟨y22, y23, y32, y33, ?_, ?_, ?_, ?_, hd⟩
  · linear_combination (norm := char2_ring) Y 2 0 * r02 + Y 2 1 * r12 + Y 1 3 * q01
  · linear_combination (norm := char2_ring) Y 2 1 * r13 + Y 2 0 * r03 + Y 1 2 * q01
  · linear_combination (norm := char2_ring) Y 3 0 * r02 + Y 3 1 * r12 + Y 0 3 * q01
  · linear_combination (norm := char2_ring) Y 3 1 * r13 + Y 3 0 * r03 + Y 0 2 * q01

end OctonionRank
