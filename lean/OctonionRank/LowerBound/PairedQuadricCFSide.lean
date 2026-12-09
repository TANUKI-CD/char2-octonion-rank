import OctonionRank.LowerBound.PairedQuadricCFCurve
import OctonionRank.LowerBound.PairedQuadricSmoothSideNodes

/-! Side-level lemmas for a side of common-factor type, normalized so that the common vector
is the first basis vector: all projected dyads are symmetric of rank at most one. -/

namespace OctonionRank

open Module Matrix RegularSide

variable {F : Type*} [Field F]

namespace RegularSide

variable (s : RegularSide F)

/-- A functional reading a linear combination of entries of the lower `3 × 3` block. -/
def blockFun (c : Fin 3 → Fin 3 → F) : Matrix (Fin 4) (Fin 4) F →ₗ[F] F where
  toFun D := ∑ k, ∑ l, c k l * D k.succ l.succ
  map_add' D E := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' r D := by simp [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _;
                      apply Finset.sum_congr rfl; intro l _; ring

/-- A functional vanishing on all dyads vanishes on all alternating matrices. -/
theorem functional_alt_of_dyads (f : Matrix (Fin 4) (Fin 4) F →ₗ[F] F)
    (hf : ∀ t, f (s.dyad t) = 0) {A : Matrix (Fin 4) (Fin 4) F} (hA : IsAltMatrix A) :
    f A = 0 := by
  by_contra h
  obtain ⟨t, ht⟩ := s.exists_functional_dyad_ne_zero f hA h
  exact ht (hf t)

theorem blockFun_stdWedge (c : Fin 3 → Fin 3 → F) (k l : Fin 3) (hkl : k ≠ l) :
    blockFun c (stdWedge k.succ l.succ) = c k l + c l k := by
  simp only [blockFun, LinearMap.coe_mk, AddHom.coe_mk, stdWedge, polarPart_dyadMatrix,
    Fin.sum_univ_three]
  fin_cases k <;> fin_cases l <;> simp [Pi.single_apply] at hkl ⊢ <;> ring

/-- One row of the lower block against a vector. -/
def rowFun (k : Fin 3) (μ : Fin 3 → F) : Matrix (Fin 4) (Fin 4) F →ₗ[F] F where
  toFun D := ∑ l, μ l * D k.succ l.succ
  map_add' D E := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' r D := by simp [Finset.mul_sum]; apply Finset.sum_congr rfl; intro l _; ring

theorem rowFun_stdWedge (k l : Fin 3) (hkl : k ≠ l) (μ : Fin 3 → F) :
    rowFun k μ (stdWedge k.succ l.succ) = μ l := by
  simp only [rowFun, LinearMap.coe_mk, AddHom.coe_mk, stdWedge, polarPart_dyadMatrix,
    Fin.sum_univ_three]
  fin_cases k <;> fin_cases l <;> simp [Pi.single_apply] at hkl ⊢

/-- Projected diagonal entries with square coefficients vanishing on all labels. -/
theorem cf_diag_square_zero [CharP F 2]
    (hproj : ∀ t (i j : Fin 3), s.x t i.succ * s.y t j.succ = s.x t j.succ * s.y t i.succ)
    (μ : Fin 3 → F) (h : ∀ t, ∑ k, μ k ^ 2 * (s.x t k.succ * s.y t k.succ) = 0) : μ = 0 := by
  -- every label kills `D ↦ Σ_l D_{k+1,l+1} μ_l`
  have hkill : ∀ k t, rowFun k μ (s.dyad t) = 0 := by
    intro k t
    have hsq : (∑ j, μ j * s.x t j.succ) * (∑ j, μ j * s.y t j.succ) = 0 := by
      have := h t
      simp only [Fin.sum_univ_three] at this ⊢
      have p01 := hproj t 0 1; have p02 := hproj t 0 2; have p12 := hproj t 1 2
      linear_combination (norm := char2_ring) this + μ 0 * μ 1 * p01 + μ 0 * μ 2 * p02 +
        μ 1 * μ 2 * p12
    simp only [rowFun, LinearMap.coe_mk, AddHom.coe_mk, dyad]
    rcases mul_eq_zero.mp hsq with h0 | h0
    · calc ∑ l, μ l * (s.x t k.succ * s.y t l.succ) = ∑ l, μ l * (s.x t l.succ * s.y t k.succ) :=
            Finset.sum_congr rfl fun l _ => by rw [hproj t k l]
        _ = (∑ l, μ l * s.x t l.succ) * s.y t k.succ := by rw [Finset.sum_mul]; congr 1; ext l; ring
        _ = 0 := by rw [h0, zero_mul]
    · calc ∑ l, μ l * (s.x t k.succ * s.y t l.succ) = s.x t k.succ * ∑ l, μ l * s.y t l.succ := by
            rw [Finset.mul_sum]; congr 1; ext l; ring
        _ = 0 := by rw [h0, mul_zero]
  funext l
  obtain ⟨k, hk⟩ : ∃ k : Fin 3, k ≠ l := by
    by_cases hl : l = 0
    · exact ⟨1, by rw [hl]; decide⟩
    · exact ⟨0, fun h => hl h.symm⟩
  have hA := s.functional_alt_of_dyads _ (hkill k)
    (polarPart_dyadMatrix_isAlt (Pi.single k.succ 1 : Vec 4 F) (Pi.single l.succ 1))
  rw [← stdWedge, rowFun_stdWedge k l hk] at hA
  exact hA

/-- The conic obstruction for a side of common-factor type. -/
theorem cf_conic_false [CharP F 2] [IsAlgClosed F]
    (hproj : ∀ t (i j : Fin 3), s.x t i.succ * s.y t j.succ = s.x t j.succ * s.y t i.succ)
    (Q : Fin 3 → Fin 3 → F) (g : Fin 10 → Fin 3 → F) (ρ : Fin 10 → F)
    (hQ : ∃ y, quad3 Q y ≠ 0) (hQg : ∀ t, quad3 Q (g t) = 0)
    (hdiag : ∀ t k, s.x t k.succ * s.y t k.succ = ρ t * g t k ^ 2) : False := by
  -- the projected dyads are `ρ g gᵀ`
  have hB : ∀ t k l, s.x t k.succ * s.y t l.succ = ρ t * (g t k * g t l) := by
    intro t k l
    have hsq : (s.x t k.succ * s.y t l.succ) ^ 2 = (ρ t * (g t k * g t l)) ^ 2 := by
      have e : (s.x t k.succ * s.y t l.succ) ^ 2 =
          (s.x t k.succ * s.y t k.succ) * (s.x t l.succ * s.y t l.succ) := by
        have := hproj t k l
        linear_combination (s.x t k.succ * s.y t l.succ) * this
      rw [e, hdiag, hdiag]; ring
    have : (s.x t k.succ * s.y t l.succ - ρ t * (g t k * g t l)) ^ 2 = 0 := by
      linear_combination (norm := char2_ring) hsq
    exact sub_eq_zero.mp (pow_eq_zero_iff (by norm_num) |>.mp this)
  -- the quadratic functional kills all dyads, hence the alternating matrices
  have hkill : ∀ t, blockFun Q (s.dyad t) = 0 := by
    intro t
    simp only [blockFun, LinearMap.coe_mk, AddHom.coe_mk, dyad, hB]
    have := hQg t
    simp only [quad3] at this
    calc ∑ k, ∑ l, Q k l * (ρ t * (g t k * g t l)) = ρ t * ∑ k, ∑ l, Q k l * g t k * g t l := by
          rw [Finset.mul_sum]; congr 1; ext k; rw [Finset.mul_sum]; congr 1; ext l; ring
      _ = 0 := by rw [this, mul_zero]
  have hsym : ∀ k l, k ≠ l → Q k l + Q l k = 0 := by
    intro k l hkl
    have hA := s.functional_alt_of_dyads _ hkill
      (polarPart_dyadMatrix_isAlt (Pi.single k.succ 1 : Vec 4 F) (Pi.single l.succ 1))
    rwa [← stdWedge, blockFun_stdWedge _ k l hkl] at hA
  have hquad : ∀ y, quad3 Q y = ∑ k, Q k k * y k ^ 2 := by
    intro y
    simp only [quad3, Fin.sum_univ_three]
    have h01 := hsym 0 1 (by decide); have h02 := hsym 0 2 (by decide)
    have h12 := hsym 1 2 (by decide)
    linear_combination (y 0 * y 1) * h01 + (y 0 * y 2) * h02 + (y 1 * y 2) * h12
  -- the diagonal part
  choose μ hμ using fun k => IsAlgClosed.exists_pow_nat_eq (Q k k) (by norm_num : 0 < 2)
  have hμ0 : μ = 0 := by
    apply s.cf_diag_square_zero hproj μ
    intro t
    simp only [hμ, hdiag]
    have := hQg t
    rw [hquad] at this
    calc ∑ k, Q k k * (ρ t * g t k ^ 2) = ρ t * ∑ k, Q k k * g t k ^ 2 := by
          rw [Finset.mul_sum]; congr 1; ext k; ring
      _ = 0 := by rw [this, mul_zero]
  obtain ⟨y, hy⟩ := hQ
  apply hy
  rw [hquad]
  simp [← hμ, hμ0]

/-- Final step of the smooth–common-factor exclusion: if the off-diagonal entries `(0,1)` and
`(2,3)` of the first side are fixed linear functions of the lower block of the paired side,
the Hodge pairing is impossible. -/
theorem smooth_cf_final [CharP F 2] (s₁ s₂ : RegularSide F) (hα : ∀ t, s₂.α t = s₁.α t)
    (Y : Matrix (Fin 4) (Fin 4) F) (c : F) (hY : IsUnit Y) (hc : c ≠ 0)
    (hA : ∀ v, s₂.A v = hodgePsi Y c (s₁.A v)) (θP θQ : Fin 3 → Fin 3 → F)
    (hP : ∀ t, s₁.dyad t 0 1 = blockFun θP (s₂.dyad t))
    (hQ : ∀ t, s₁.dyad t 2 3 = blockFun θQ (s₂.dyad t)) : False := by
  have hlin : ∀ (i j : Fin 4) (θ : Fin 3 → Fin 3 → F),
      (∀ t, s₁.dyad t i j = blockFun θ (s₂.dyad t)) → ∀ v, s₁.A v i j = blockFun θ (s₂.A v) := by
    intro i j θ h v
    rw [s₁.A_eq_sum, s₂.A_eq_sum, map_sum, Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro t _
    rw [map_smul, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, h t, hα]
  have hdY := (Matrix.isUnit_iff_isUnit_det Y).mp hY
  set f := Y⁻¹.mulVec (Pi.single 0 1) with hf
  -- the matrices whose images are the first-row wedges
  have key : ∀ k : Fin 4, k ≠ 0 →
      RegularSide.polarPart (dyadMatrix f (Y⁻¹.mulVec (Pi.single k 1))) 2 3 = 0 ∧
      RegularSide.polarPart (dyadMatrix f (Y⁻¹.mulVec (Pi.single k 1))) 0 1 = 0 := by
    intro k hk
    set Wd := RegularSide.polarPart (dyadMatrix f (Y⁻¹.mulVec (Pi.single k 1))) with hWd
    have hWalt : IsAltMatrix Wd := polarPart_dyadMatrix_isAlt _ _
    have hWd' : Wd = Y⁻¹ * stdWedge 0 k * Y⁻¹ᵀ := by rw [stdWedge, wedge_congr]
    set Mk := hodgeAlt (c⁻¹ • Wd)
    have hMk : IsAltMatrix Mk := hodgeAlt_isAlt _
    obtain ⟨v, hv⟩ := s₁.onto Mk hMk
    have hΨ : s₂.A v = stdWedge 0 k := by
      rw [hA, hv, hodgePsi, hodgeAlt_hodgeAlt (isAlt_smul _ hWalt), hWd', Matrix.mul_smul,
        Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hc, one_smul]
      simp only [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdY, Matrix.one_mul]
      rw [Matrix.mul_assoc, ← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hdY,
        Matrix.transpose_one, Matrix.mul_one]
    have hblock : ∀ θ : Fin 3 → Fin 3 → F, blockFun θ (stdWedge 0 k) = 0 := by
      intro θ
      simp [blockFun, stdWedge, polarPart_dyadMatrix, Pi.single_apply, Fin.succ_ne_zero]
    have h01 := hlin 0 1 θP hP v
    have h23 := hlin 2 3 θQ hQ v
    rw [hΨ, hblock, hv] at h01 h23
    simp only [Mk, hodgeAlt, Matrix.smul_apply, smul_eq_mul] at h01 h23
    simp at h01 h23
    exact ⟨h01.resolve_left hc, h23.resolve_left hc⟩
  -- the two row vectors vanish on the columns of `Y⁻¹`
  have hrow : ∀ r : Fin 4 → F, (∀ k, ∑ j, r j * Y⁻¹ j k = 0) → r = 0 := by
    intro r hr
    have h0 : Matrix.vecMul r Y⁻¹ = 0 := funext fun k => by simpa [Matrix.vecMul, dotProduct] using hr k
    have := congrArg (fun z => Matrix.vecMul z Y) h0
    simp only [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hdY, Matrix.vecMul_one,
      Matrix.zero_vecMul] at this
    exact this
  have hcol : ∀ k j, (Y⁻¹.mulVec (Pi.single k 1)) j = Y⁻¹ j k := by
    intro k j; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hfj : ∀ j, Y⁻¹ j 0 = f j := fun j => by rw [hf]; exact (hcol 0 j).symm
  have hr1 := hrow ![0, 0, f 3, f 2] (fun k => by
    by_cases hk : k = 0
    · subst hk; simp [Fin.sum_univ_four]; rw [hfj 2, hfj 3]; char2_ring
    · have := (key k hk).1
      simp only [polarPart_dyadMatrix, hcol] at this
      simp [Fin.sum_univ_four]; linear_combination this)
  have hr2 := hrow ![f 1, f 0, 0, 0] (fun k => by
    by_cases hk : k = 0
    · subst hk; simp [Fin.sum_univ_four]; rw [hfj 0, hfj 1]; char2_ring
    · have := (key k hk).2
      simp only [polarPart_dyadMatrix, hcol] at this
      simp [Fin.sum_univ_four]; linear_combination this)
  have hf0 : f = 0 := by
    have a := congrFun hr1 2; have b := congrFun hr1 3
    have c' := congrFun hr2 0; have d := congrFun hr2 1
    simp at a b c' d
    funext i; fin_cases i <;> simp [d, c', b, a]
  have := congrArg Y.mulVec hf0
  rw [hf, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdY, Matrix.one_mulVec,
    Matrix.mulVec_zero] at this
  have := congrFun this 0
  simp at this

end RegularSide

end OctonionRank
