import OctonionRank.LowerBound.PairedQuadricNormals

/-! Normal forms of a four-dimensional polar span with irreducible Pfaffian. After a
congruence it is either the smooth space `{M₀₁ = M₂₃ = 0}` (the wedges `P ∧ Q` of two
complementary planes) or the cone space `{M₂₃ = 0, M₀₂ = M₁₃}`. -/

namespace OctonionRank

open Module Matrix RegularSide

variable {F : Type*} [Field F]

/-- The wedge `eᵢ ∧ eⱼ` of two standard vectors. -/
def stdWedge (i j : Fin 4) : Matrix (Fin 4) (Fin 4) F :=
  RegularSide.polarPart (dyadMatrix (Pi.single i 1) (Pi.single j 1))

theorem pfPolar_stdWedge01 (M : Matrix (Fin 4) (Fin 4) F) : pfPolar (stdWedge 0 1) M = M 2 3 := by
  simp [pfPolar, stdWedge, polarPart_dyadMatrix, Pi.single_apply]

theorem pfPolar_stdWedge23 (M : Matrix (Fin 4) (Fin 4) F) : pfPolar (stdWedge 2 3) M = M 0 1 := by
  simp [pfPolar, stdWedge, polarPart_dyadMatrix, Pi.single_apply]

theorem altPf_stdWedge01 : altPf (stdWedge 0 1 : Matrix (Fin 4) (Fin 4) F) = 0 := by
  simp [altPf, stdWedge, polarPart_dyadMatrix, Pi.single_apply]

/-- Polar space of smooth type. -/
def SmoothPolar (M : Matrix (Fin 4) (Fin 4) F) : Prop := M 0 1 = 0 ∧ M 2 3 = 0

/-- Polar space of cone type. -/
def ConePolar (M : Matrix (Fin 4) (Fin 4) F) : Prop := M 2 3 = 0 ∧ M 0 2 = M 1 3

theorem congr_stdWedge01 {Z : Matrix (Fin 4) (Fin 4) F} (h0 : Z.mulVec (Pi.single 0 1) = Pi.single 0 1)
    (h1 : Z.mulVec (Pi.single 1 1) = Pi.single 1 1) : Z * stdWedge 0 1 * Zᵀ = stdWedge 0 1 := by
  rw [stdWedge, wedge_congr, h0, h1]

/-- Smooth case of the normal form. -/
theorem normal_case_smooth [CharP F 2] (m : Matrix (Fin 4) (Fin 4) F) (hm : IsAltMatrix m)
    (hind : ∀ a b : F, a • stdWedge 0 1 + b • m = 0 → a = 0 ∧ b = 0) (h23 : m 2 3 ≠ 0)
    (S : Set (Matrix (Fin 4) (Fin 4) F))
    (hS : ∀ M ∈ S, IsAltMatrix M ∧ M 2 3 = 0 ∧ pfPolar m M = 0) :
    ∃ Z : Matrix (Fin 4) (Fin 4) F, IsUnit Z ∧ ∀ M ∈ S, SmoothPolar (Z * M * Zᵀ) := by
  set s := altPf m / m 2 3 with hs
  set w := m + s • stdWedge 0 1 with hw
  have hwalt : IsAltMatrix w := isAlt_add hm (isAlt_smul s (polarPart_dyadMatrix_isAlt _ _))
  have hpfw : altPf w = 0 := by
    rw [hw, altPf_add, altPf_smul, altPf_stdWedge01, pfPolar_comm, pfPolar_smul_left,
      pfPolar_stdWedge01, hs]
    field_simp
    char2_ring
  have hw0 : w ≠ 0 := by
    intro h
    have := (hind s 1 (by rw [one_smul, add_comm, ← hw, h])).2
    exact one_ne_zero this
  obtain ⟨c, d, hcd⟩ := exists_wedge_of_altPf_zero hwalt hpfw hw0
  have hdet : (Matrix.of ![Pi.single 0 1, Pi.single 1 1, c, d]).det ≠ 0 := by
    rw [← pfPolar_wedge_det, ← hcd]
    change pfPolar (stdWedge 0 1) w ≠ 0
    rw [hw, pfPolar_comm, pfPolar_add_left, pfPolar_smul_left, pfPolar_comm, pfPolar_stdWedge01,
      pfPolar_comm, pfPolar_stdWedge01]
    simpa [stdWedge, polarPart_dyadMatrix, Pi.single_apply] using h23
  obtain ⟨Z, hZ, hZv⟩ := exists_unit_of_det_ne_zero _ hdet
  have hZ0 : Z.mulVec (Pi.single 0 1) = Pi.single 0 1 := hZv 0
  have hZ1 : Z.mulVec (Pi.single 1 1) = Pi.single 1 1 := hZv 1
  have hZ2 : Z.mulVec c = Pi.single 2 1 := hZv 2
  have hZ3 : Z.mulVec d = Pi.single 3 1 := hZv 3
  refine ⟨Z, hZ, fun M hM => ?_⟩
  obtain ⟨hMa, hM23, hMm⟩ := hS M hM
  have e1 := pfPolar_congr Z (polarPart_dyadMatrix_isAlt (Pi.single 0 1 : Vec 4 F) (Pi.single 1 1)) hMa
  rw [← stdWedge, congr_stdWedge01 hZ0 hZ1, pfPolar_stdWedge01, pfPolar_stdWedge01, hM23,
    mul_zero] at e1
  have e2 := pfPolar_congr Z hwalt hMa
  rw [hcd, wedge_congr, hZ2, hZ3, ← hcd, hw, pfPolar_add_left, pfPolar_smul_left,
    pfPolar_stdWedge01, hMm, hM23] at e2
  have e2' : pfPolar (stdWedge 2 3) (Z * M * Zᵀ) = 0 := by
    rw [stdWedge]; simpa using e2
  rw [pfPolar_stdWedge23] at e2'
  exact ⟨e2', e1⟩

/-- The block congruence normalizing the mixed block in the cone case. -/
def coneBlock (m : Matrix (Fin 4) (Fin 4) F) : Matrix (Fin 4) (Fin 4) F :=
  let δ := m 0 2 * m 1 3 + m 0 3 * m 1 2
  !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, m 1 3 / δ, m 1 2 / δ; 0, 0, m 0 3 / δ, m 0 2 / δ]

theorem coneBlock_isUnit [CharP F 2] (m : Matrix (Fin 4) (Fin 4) F)
    (hδ : m 0 2 * m 1 3 + m 0 3 * m 1 2 ≠ 0) : IsUnit (coneBlock m) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  have h : (coneBlock m).det * (m 0 2 * m 1 3 + m 0 3 * m 1 2) = 1 := by
    have hδ' : m 1 3 * m 0 2 + m 0 3 * m 1 2 ≠ 0 := by rwa [mul_comm (m 1 3)]
    rw [det_four_explicit]
    simp [coneBlock, CharTwo.sub_eq_add]
    field_simp
  intro h0
  rw [h0, zero_mul] at h
  exact zero_ne_one h

theorem coneBlock_pfPolar [CharP F 2] {m : Matrix (Fin 4) (Fin 4) F} (hm : IsAltMatrix m)
    (h23 : m 2 3 = 0) (hδ : m 0 2 * m 1 3 + m 0 3 * m 1 2 ≠ 0) (N : Matrix (Fin 4) (Fin 4) F) :
    pfPolar (coneBlock m * m * (coneBlock m)ᵀ) N =
      m 0 1 * N 2 3 + N 1 3 + N 0 2 := by
  obtain ⟨hd, hs⟩ := hm
  have e10 := hs 1 0; have e20 := hs 2 0; have e30 := hs 3 0
  have e21 := hs 2 1; have e31 := hs 3 1; have e32 := hs 3 2
  simp only [pfPolar, coneBlock, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
  simp [hd 0, hd 1, hd 2, hd 3, e10, e20, e30, e21, e31, e32, h23]
  field_simp
  char2_ring

/-- Cone case of the normal form. -/
theorem normal_case_cone [CharP F 2] (m : Matrix (Fin 4) (Fin 4) F) (hm : IsAltMatrix m)
    (h23 : m 2 3 = 0) (hδ : m 0 2 * m 1 3 + m 0 3 * m 1 2 ≠ 0)
    (S : Set (Matrix (Fin 4) (Fin 4) F))
    (hS : ∀ M ∈ S, IsAltMatrix M ∧ M 2 3 = 0 ∧ pfPolar m M = 0) :
    ∃ Z : Matrix (Fin 4) (Fin 4) F, IsUnit Z ∧ ∀ M ∈ S, ConePolar (Z * M * Zᵀ) := by
  have hZ0 : (coneBlock m).mulVec (Pi.single 0 1) = Pi.single 0 1 := by
    funext i; fin_cases i <;> simp [coneBlock, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hZ1 : (coneBlock m).mulVec (Pi.single 1 1) = Pi.single 1 1 := by
    funext i; fin_cases i <;> simp [coneBlock, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  refine ⟨coneBlock m, coneBlock_isUnit m hδ, fun M hM => ?_⟩
  obtain ⟨hMa, hM23, hMm⟩ := hS M hM
  have e1 := pfPolar_congr (coneBlock m)
    (polarPart_dyadMatrix_isAlt (Pi.single 0 1 : Vec 4 F) (Pi.single 1 1)) hMa
  rw [← stdWedge, congr_stdWedge01 hZ0 hZ1, pfPolar_stdWedge01, pfPolar_stdWedge01, hM23,
    mul_zero] at e1
  have e2 := pfPolar_congr (coneBlock m) hm hMa
  rw [coneBlock_pfPolar hm h23 hδ, hMm, mul_zero, e1, mul_zero, zero_add] at e2
  refine ⟨e1, ?_⟩
  linear_combination (norm := char2_ring) e2

/-- A linear functional reading one entry. -/
def entryLin (i j : Fin 4) : Matrix (Fin 4) (Fin 4) F →ₗ[F] F where
  toFun M := M i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem entryLin_apply (i j : Fin 4) (M : Matrix (Fin 4) (Fin 4) F) : entryLin i j M = M i j := rfl

/-- Reducible case: the Pfaffian factors on the polar space. -/
theorem normal_case_reducible [CharP F 2] (m : Matrix (Fin 4) (Fin 4) F) (hm : IsAltMatrix m)
    (hind : ∀ a b : F, a • stdWedge 0 1 + b • m = 0 → a = 0 ∧ b = 0)
    (h23 : m 2 3 = 0) (hδ : m 0 2 * m 1 3 + m 0 3 * m 1 2 = 0) :
    ∃ L₁ L₂ : Matrix (Fin 4) (Fin 4) F →ₗ[F] F, ∀ M : Matrix (Fin 4) (Fin 4) F, IsAltMatrix M →
      M 2 3 = 0 → pfPolar m M = 0 → altPf M = L₁ M * L₂ M := by
  obtain ⟨hd, hs⟩ := hm
  have hX : m 0 2 ≠ 0 ∨ m 0 3 ≠ 0 ∨ m 1 2 ≠ 0 ∨ m 1 3 ≠ 0 := by
    by_contra h
    push Not at h
    have := (hind (m 0 1) 1 (by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [stdWedge, polarPart_dyadMatrix, hd, h.1, h.2.1, h.2.2.1, h.2.2.2, h23, ← hs 1 0,
          ← hs 2 0, ← hs 3 0, ← hs 2 1, ← hs 3 1, ← hs 3 2]
      all_goals simp [hs 1 0, hs 2 0, hs 3 0, hs 2 1, hs 3 1, hs 3 2, h.1, h.2.1, h.2.2.1,
        h.2.2.2, h23, CharTwo.add_self_eq_zero])).2
    exact one_ne_zero this
  by_cases h02 : m 0 2 ≠ 0
  · refine ⟨(m 0 2 ^ 2)⁻¹ • (m 0 3 • entryLin 0 2 + m 0 2 • entryLin 0 3),
      m 1 2 • entryLin 0 2 + m 0 2 • entryLin 1 2, fun M hM hM23 hMm => ?_⟩
    simp only [altPf, LinearMap.smul_apply, LinearMap.add_apply, entryLin_apply, smul_eq_mul,
      hM23]
    simp only [pfPolar, hM23, hs 1 0, hs 2 0, hs 3 0, hs 2 1, hs 3 1, hs 3 2, h23] at hMm
    field_simp
    linear_combination (norm := char2_ring) (M 0 2 * m 0 2) * hMm + M 0 2 ^ 2 * hδ
  push Not at h02
  by_cases h03 : m 0 3 ≠ 0
  · have h12 : m 1 2 = 0 := by
      rw [h02, zero_mul, zero_add] at hδ
      exact (mul_eq_zero.mp hδ).resolve_left h03
    refine ⟨(m 0 3)⁻¹ • entryLin 0 2, m 0 3 • entryLin 1 3 + m 1 3 • entryLin 0 3,
      fun M hM hM23 hMm => ?_⟩
    simp only [altPf, LinearMap.smul_apply, LinearMap.add_apply, entryLin_apply, smul_eq_mul,
      hM23]
    simp only [pfPolar, hM23, h23, h02, h12] at hMm
    field_simp
    linear_combination (norm := char2_ring) M 0 3 * hMm
  push Not at h03
  by_cases h12 : m 1 2 ≠ 0
  · refine ⟨(m 1 2)⁻¹ • entryLin 0 2, m 1 2 • entryLin 1 3 + m 1 3 • entryLin 1 2,
      fun M hM hM23 hMm => ?_⟩
    simp only [altPf, LinearMap.smul_apply, LinearMap.add_apply, entryLin_apply, smul_eq_mul,
      hM23]
    simp only [pfPolar, hM23, h23, h02, h03] at hMm
    field_simp
    linear_combination (norm := char2_ring) M 1 2 * hMm
  push Not at h12
  have h13 : m 1 3 ≠ 0 := by
    rcases hX with h | h | h | h
    · exact absurd h02 h
    · exact absurd h03 h
    · exact absurd h12 h
    · exact h
  refine ⟨entryLin 0 3, entryLin 1 2, fun M hM hM23 hMm => ?_⟩
  simp only [altPf, entryLin_apply, hM23]
  simp only [pfPolar, hM23, h23, h02, h03, h12] at hMm
  have : M 0 2 = 0 := by
    have : m 1 3 * M 0 2 = 0 := by linear_combination (norm := char2_ring) hMm
    exact (mul_eq_zero.mp this).resolve_left h13
  rw [this]; ring

/-- Normal form of a four-dimensional polar space with irreducible Pfaffian. -/
theorem exists_polar_normal_form [CharP F 2] [IsAlgClosed F]
    (U : Submodule F (Matrix (Fin 4) (Fin 4) F)) (hU : U ≤ altSubmodule F)
    (h4 : finrank F U = 4)
    (hirr : ∀ l₁ l₂ : Matrix (Fin 4) (Fin 4) F →ₗ[F] F, ¬ ∀ M ∈ U, altPf M = l₁ M * l₂ M) :
    ∃ Z : Matrix (Fin 4) (Fin 4) F, IsUnit Z ∧
      ((∀ M ∈ U, SmoothPolar (Z * M * Zᵀ)) ∨ (∀ M ∈ U, ConePolar (Z * M * Zᵀ))) := by
  obtain ⟨N₁, N₂, hN₁, hN₂, hind, hperp⟩ := exists_normals U hU h4
  -- an isotropic normal `w` and a second normal `n`
  have hwn : ∃ w n : Matrix (Fin 4) (Fin 4) F, IsAltMatrix w ∧ IsAltMatrix n ∧ altPf w = 0 ∧
      (∀ a b : F, a • w + b • n = 0 → a = 0 ∧ b = 0) ∧
      ∀ M ∈ U, pfPolar w M = 0 ∧ pfPolar n M = 0 := by
    by_cases h0 : altPf N₁ = 0
    · exact ⟨N₁, N₂, hN₁, hN₂, h0, hind, hperp⟩
    · obtain ⟨t, ht⟩ := IsAlgClosed.exists_root
        (Polynomial.C (altPf N₁) * Polynomial.X ^ 2 + Polynomial.C (pfPolar N₁ N₂) * Polynomial.X +
          Polynomial.C (altPf N₂)) (by
          rw [Polynomial.degree_quadratic h0]; decide)
      simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X] at ht
      refine ⟨t • N₁ + N₂, N₁, isAlt_add (isAlt_smul t hN₁) hN₂, hN₁, ?_, fun a b hab => ?_,
        fun M hM => ⟨?_, (hperp M hM).1⟩⟩
      · rw [altPf_add, altPf_smul, pfPolar_smul_left]
        linear_combination ht
      · have e : (a * t + b) • N₁ + a • N₂ = 0 := by
          rw [← hab, smul_add, smul_smul, add_smul]; abel
        obtain ⟨h1, h2⟩ := hind _ _ e
        refine ⟨h2, ?_⟩
        rw [h2, zero_mul, zero_add] at h1; exact h1
      · rw [pfPolar_add_left, pfPolar_smul_left, (hperp M hM).1, (hperp M hM).2]; ring
  obtain ⟨w, n, hw, hn, hpfw, hwn, hperp'⟩ := hwn
  have hw0 : w ≠ 0 := by
    intro h
    have := (hwn 1 0 (by rw [h]; simp)).1
    exact one_ne_zero this
  obtain ⟨a, b, hab⟩ := exists_wedge_of_altPf_zero hw hpfw hw0
  obtain ⟨c, d, hcd⟩ := exists_wedge_completion a b (hab ▸ hw0)
  obtain ⟨Z₁, hZ₁, hZ₁v⟩ := exists_unit_of_det_ne_zero _ hcd
  have hZ₁a : Z₁.mulVec a = Pi.single 0 1 := hZ₁v 0
  have hZ₁b : Z₁.mulVec b = Pi.single 1 1 := hZ₁v 1
  have hwZ : Z₁ * w * Z₁ᵀ = stdWedge 0 1 := by rw [hab, wedge_congr, hZ₁a, hZ₁b]; rfl
  set m := Z₁ * n * Z₁ᵀ with hmdef
  have hm : IsAltMatrix m := isAlt_congr Z₁ hn
  have hdetZ : Z₁.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det Z₁).mp hZ₁).ne_zero
  have hind₁ : ∀ x y : F, x • stdWedge 0 1 + y • m = 0 → x = 0 ∧ y = 0 := by
    intro x y hxy
    apply hwn x y
    apply congrLin_injective hZ₁
    simp only [congrLin, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, map_zero, Matrix.mul_zero, Matrix.zero_mul]
    rw [hwZ, ← hmdef]; exact hxy
  have hS : ∀ M ∈ U, IsAltMatrix (Z₁ * M * Z₁ᵀ) ∧ (Z₁ * M * Z₁ᵀ) 2 3 = 0 ∧
      pfPolar m (Z₁ * M * Z₁ᵀ) = 0 := by
    intro M hM
    have hMa : IsAltMatrix M := hU hM
    have e1 := pfPolar_congr Z₁ hw hMa
    rw [hwZ, pfPolar_stdWedge01, (hperp' M hM).1, mul_zero] at e1
    have e2 := pfPolar_congr Z₁ hn hMa
    rw [(hperp' M hM).2, mul_zero] at e2
    exact ⟨isAlt_congr Z₁ hMa, e1, e2⟩
  let S : Set (Matrix (Fin 4) (Fin 4) F) := (fun M => Z₁ * M * Z₁ᵀ) '' U
  have hS' : ∀ M ∈ S, IsAltMatrix M ∧ M 2 3 = 0 ∧ pfPolar m M = 0 := by
    rintro _ ⟨M, hM, rfl⟩; exact hS M hM
  have hcomb : ∀ Z₂ : Matrix (Fin 4) (Fin 4) F, ∀ M, (Z₂ * Z₁) * M * (Z₂ * Z₁)ᵀ =
      Z₂ * (Z₁ * M * Z₁ᵀ) * Z₂ᵀ := by
    intro Z₂ M; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  by_cases h23 : m 2 3 ≠ 0
  · obtain ⟨Z₂, hZ₂, hZ₂S⟩ := normal_case_smooth m hm hind₁ h23 S hS'
    exact ⟨Z₂ * Z₁, hZ₂.mul hZ₁, Or.inl fun M hM => by
      rw [hcomb]; exact hZ₂S _ ⟨M, hM, rfl⟩⟩
  push Not at h23
  by_cases hδ : m 0 2 * m 1 3 + m 0 3 * m 1 2 ≠ 0
  · obtain ⟨Z₂, hZ₂, hZ₂S⟩ := normal_case_cone m hm h23 hδ S hS'
    exact ⟨Z₂ * Z₁, hZ₂.mul hZ₁, Or.inr fun M hM => by
      rw [hcomb]; exact hZ₂S _ ⟨M, hM, rfl⟩⟩
  push Not at hδ
  exfalso
  obtain ⟨L₁, L₂, hL⟩ := normal_case_reducible m hm hind₁ h23 hδ
  apply hirr ((Z₁.det)⁻¹ • L₁.comp (congrLin Z₁)) (L₂.comp (congrLin Z₁))
  intro M hM
  obtain ⟨hMa, hM23, hMm⟩ := hS M hM
  have := hL _ hMa hM23 hMm
  rw [altPf_congr Z₁ (hU hM)] at this
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul]
  change altPf M = Z₁.det⁻¹ * L₁ (Z₁ * M * Z₁ᵀ) * L₂ (Z₁ * M * Z₁ᵀ)
  rw [mul_assoc, ← this, ← mul_assoc, inv_mul_cancel₀ hdetZ, one_mul]

end OctonionRank
