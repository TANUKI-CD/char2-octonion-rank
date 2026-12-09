import OctonionRank.LowerBound.PairedQuadricSmoothCurve

/-! The node data of a side whose polar parts are of smooth type. -/

namespace OctonionRank

open Module Matrix RegularSide

variable {F : Type*} [Field F]

/-- The mixed `(P,Q)` block of a `4 × 4` matrix. -/
def blockU (M : Matrix (Fin 4) (Fin 4) F) : Matrix (Fin 2) (Fin 2) F :=
  !![M 0 2, M 0 3; M 1 2, M 1 3]

/-- The alternating matrix of smooth type with a given mixed block. -/
def embedSmooth : Matrix (Fin 2) (Fin 2) F →ₗ[F] Matrix (Fin 4) (Fin 4) F where
  toFun u := !![0, 0, u 0 0, u 0 1; 0, 0, u 1 0, u 1 1; u 0 0, u 1 0, 0, 0; u 0 1, u 1 1, 0, 0]
  map_add' u v := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_smul' c u := by ext i j; fin_cases i <;> fin_cases j <;> simp

theorem embedSmooth_blockU {M : Matrix (Fin 4) (Fin 4) F} (hM : IsAltMatrix M)
    (hs : SmoothPolar M) : embedSmooth (blockU M) = M := by
  obtain ⟨hd, hsym⟩ := hM
  have h10 : M 1 0 = 0 := by rw [hsym 1 0]; exact hs.1
  have h32 : M 3 2 = 0 := by rw [hsym 3 2]; exact hs.2
  have h20 := hsym 2 0; have h30 := hsym 3 0; have h21 := hsym 2 1; have h31 := hsym 3 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [embedSmooth, blockU, hd, hs.1, hs.2, h10, h32, h20, h30,
    h21, h31]

/-- A pair of diagonal entries. -/
def diagPair (i j : Fin 4) : Matrix (Fin 4) (Fin 4) F →ₗ[F] (Fin 2 → F) where
  toFun D := ![D i i, D j j]
  map_add' D E := by funext k; fin_cases k <;> simp
  map_smul' c D := by funext k; fin_cases k <;> simp

theorem diagPair_alt (i j : Fin 4) (M : Matrix (Fin 4) (Fin 4) F) (hM : IsAltMatrix M) :
    diagPair i j M = 0 := by
  funext k; fin_cases k <;> simp [diagPair, hM.1]

namespace RegularSide

/-- Linear functions of the dyads of a paired side that kill the alternating matrices factor
through the polar parts of a four-dimensional side. -/
theorem factor_cross (s₁ s₂ : RegularSide F) [CharP F 2] (hα : ∀ t, s₂.α t = s₁.α t)
    (hind₁ : LinearIndependent F s₁.dyad) (h4 : finrank F s₁.polarSpan = 4)
    {X : Type*} [AddCommGroup X] [Module F X] (g : Matrix (Fin 4) (Fin 4) F →ₗ[F] X)
    (hg : ∀ M, IsAltMatrix M → g M = 0) :
    ∃ g' : Matrix (Fin 4) (Fin 4) F →ₗ[F] X, ∀ t, g (s₂.dyad t) = g' (polarPart (s₁.dyad t)) := by
  obtain ⟨h, hh⟩ := exists_factor_of_ker_le (polarPart.comp s₁.combSig) (g.comp s₂.combSig)
    (fun c hc => by
      have halt := s₁.alt_of_polar_zero_four hind₁ h4 (s₁.combSig_mem_dyadSpan c) hc
      obtain ⟨v, hv⟩ := s₁.exists_coef_of_alt hind₁ c halt
      have e2 : s₂.combSig c = s₂.A v := by
        rw [s₂.A_eq_sum]; simp only [combSig, LinearMap.coe_mk, AddHom.coe_mk, hα, hv]
      simp only [LinearMap.comp_apply, e2]
      exact hg _ (s₂.alt v))
  refine ⟨h, fun t => ?_⟩
  have := hh (Pi.single t 1)
  simp only [LinearMap.comp_apply, combSig_single] at this
  exact this.symm

variable (s : RegularSide F)

theorem smooth_splitP [CharP F 2] (hind : LinearIndependent F s.dyad) (hx : ∀ t, s.x t ≠ 0)
    (hy : ∀ t, s.y t ≠ 0) (h4 : finrank F s.polarSpan = 4) (t : Fin 10)
    (hs : SmoothPolar (polarPart (s.dyad t))) (v : Fin 2 → F)
    (hv : Matrix.vecMul v (blockU (polarPart (s.dyad t))) = 0) :
    v 0 ^ 2 * (s.x t 0 * s.y t 0) + v 1 ^ 2 * (s.x t 1 * s.y t 1) = 0 := by
  have hne := s.polarPart_ne_zero_of_four hind hx hy h4 t
  have key : ∀ i j, polarPart (s.dyad t) i j = s.x t i * s.y t j + s.x t j * s.y t i :=
    fun _ _ => rfl
  have h01 : s.x t 0 * s.y t 1 + s.x t 1 * s.y t 0 = 0 := hs.1
  have hv0 := congrFun hv 0
  have hv1 := congrFun hv 1
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, blockU, key] at hv0 hv1
  simp at hv0 hv1
  generalize s.x t = x at *
  generalize s.y t = y at *
  by_cases hα : v 0 * x 0 + v 1 * x 1 = 0
  · linear_combination (norm := char2_ring) (v 0 * y 0 + v 1 * y 1) * hα + v 0 * v 1 * h01
  · exfalso
    apply hne
    have k0 : (v 0 * x 0 + v 1 * x 1) * y 0 = (v 0 * y 0 + v 1 * y 1) * x 0 := by
      linear_combination (norm := char2_ring) v 1 * h01
    have k1 : (v 0 * x 0 + v 1 * x 1) * y 1 = (v 0 * y 0 + v 1 * y 1) * x 1 := by
      linear_combination (norm := char2_ring) v 0 * h01
    have k2 : (v 0 * x 0 + v 1 * x 1) * y 2 = (v 0 * y 0 + v 1 * y 1) * x 2 := by
      linear_combination (norm := char2_ring) hv0
    have k3 : (v 0 * x 0 + v 1 * x 1) * y 3 = (v 0 * y 0 + v 1 * y 1) * x 3 := by
      linear_combination (norm := char2_ring) hv1
    have hk : ∀ k, (v 0 * x 0 + v 1 * x 1) * y k = (v 0 * y 0 + v 1 * y 1) * x k := by
      intro k; fin_cases k
      exacts [k0, k1, k2, k3]
    ext i j
    have : (v 0 * x 0 + v 1 * x 1) * polarPart (s.dyad t) i j = 0 := by
      rw [key]
      linear_combination (norm := char2_ring) x i * hk j + x j * hk i
    exact (mul_eq_zero.mp this).resolve_left hα

theorem smooth_splitQ [CharP F 2] (hind : LinearIndependent F s.dyad) (hx : ∀ t, s.x t ≠ 0)
    (hy : ∀ t, s.y t ≠ 0) (h4 : finrank F s.polarSpan = 4) (t : Fin 10)
    (hs : SmoothPolar (polarPart (s.dyad t))) (w : Fin 2 → F)
    (hw : (blockU (polarPart (s.dyad t))).mulVec w = 0) :
    w 0 ^ 2 * (s.x t 2 * s.y t 2) + w 1 ^ 2 * (s.x t 3 * s.y t 3) = 0 := by
  have hne := s.polarPart_ne_zero_of_four hind hx hy h4 t
  have key : ∀ i j, polarPart (s.dyad t) i j = s.x t i * s.y t j + s.x t j * s.y t i :=
    fun _ _ => rfl
  have h23 : s.x t 2 * s.y t 3 + s.x t 3 * s.y t 2 = 0 := hs.2
  have hw0 := congrFun hw 0
  have hw1 := congrFun hw 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, blockU, key] at hw0 hw1
  simp at hw0 hw1
  generalize s.x t = x at *
  generalize s.y t = y at *
  by_cases hα : w 0 * x 2 + w 1 * x 3 = 0
  · linear_combination (norm := char2_ring) (w 0 * y 2 + w 1 * y 3) * hα + w 0 * w 1 * h23
  · exfalso
    apply hne
    have k0 : (w 0 * x 2 + w 1 * x 3) * y 0 = (w 0 * y 2 + w 1 * y 3) * x 0 := by
      linear_combination (norm := char2_ring) hw0
    have k1 : (w 0 * x 2 + w 1 * x 3) * y 1 = (w 0 * y 2 + w 1 * y 3) * x 1 := by
      linear_combination (norm := char2_ring) hw1
    have k2 : (w 0 * x 2 + w 1 * x 3) * y 2 = (w 0 * y 2 + w 1 * y 3) * x 2 := by
      linear_combination (norm := char2_ring) w 1 * h23
    have k3 : (w 0 * x 2 + w 1 * x 3) * y 3 = (w 0 * y 2 + w 1 * y 3) * x 3 := by
      linear_combination (norm := char2_ring) w 0 * h23
    have hk : ∀ k, (w 0 * x 2 + w 1 * x 3) * y k = (w 0 * y 2 + w 1 * y 3) * x k := by
      intro k; fin_cases k
      exacts [k0, k1, k2, k3]
    ext i j
    have : (w 0 * x 2 + w 1 * x 3) * polarPart (s.dyad t) i j = 0 := by
      rw [key]
      linear_combination (norm := char2_ring) x i * hk j + x j * hk i
    exact (mul_eq_zero.mp this).resolve_left hα

end RegularSide

end OctonionRank
