import OctonionRank.LowerBound.PairedQuadricSmoothPairDiag

/-! For two Hodge-paired smooth sides with the same mixed blocks, the pairing preserves the two
pure entries up to the scalars `μ, ν`. This forces the congruence matrix of the pairing to be
block antidiagonal, and the pairing acts on mixed blocks by `X ↦ G Xᵀ H`, exchanging the two
rulings. -/

namespace OctonionRank

open Module Matrix RegularSide

variable {F : Type*} [Field F]

/-- The `2 × 2` exchange matrix. -/
def swapJ : Matrix (Fin 2) (Fin 2) F := !![0, 1; 1, 0]

namespace RegularSide

/-- Linear transfer: a relation between functionals on corresponding dyads of two sides with
the same coefficients passes to the alternating matrices. -/
theorem transfer_alt {s₁ s₂ : RegularSide F} (hα : ∀ t, s₂.α t = s₁.α t)
    (f g : Matrix (Fin 4) (Fin 4) F →ₗ[F] F) (h : ∀ t, g (s₂.dyad t) = f (s₁.dyad t))
    (v : Vec 6 F) : g (s₂.A v) = f (s₁.A v) := by
  rw [s₁.A_eq_sum, s₂.A_eq_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [map_smul, map_smul, h t, hα]

theorem entry_transfer {s₁ s₂ : RegularSide F} (hα : ∀ t, s₂.α t = s₁.α t) (i j : Fin 4)
    (μ : F) (h : ∀ t, s₂.dyad t i j = μ * s₁.dyad t i j) (v : Vec 6 F) :
    s₂.A v i j = μ * s₁.A v i j := by
  have := transfer_alt hα (μ • entryLin i j) (entryLin i j) (fun t => by
    simp [entryLin_apply, h t]) v
  simpa [entryLin_apply] using this

/-- The pairing matrix of two smooth sides with proportional pure entries. -/
theorem hodge_block_structure [CharP F 2] (Y : Matrix (Fin 4) (Fin 4) F) (c μ ν : F)
    (hc : c ≠ 0) (hμ : μ ≠ 0) (hν : ν ≠ 0)
    (h01 : ∀ M, IsAltMatrix M → hodgePsi Y c M 0 1 = μ * M 0 1)
    (h23 : ∀ M, IsAltMatrix M → hodgePsi Y c M 2 3 = ν * M 2 3) :
    Y 0 0 = 0 ∧ Y 0 1 = 0 ∧ Y 1 0 = 0 ∧ Y 1 1 = 0 ∧ Y 2 2 = 0 ∧ Y 2 3 = 0 ∧ Y 3 2 = 0 ∧
      Y 3 3 = 0 ∧ c * (Y 0 2 * Y 1 3 + Y 0 3 * Y 1 2) = μ ∧
      c * (Y 2 0 * Y 3 1 + Y 2 1 * Y 3 0) = ν := by
  have e (i j : Fin 4) (hij : i ≠ j) := polarPart_dyadMatrix_isAlt (F := F)
    (Pi.single i 1 : Vec 4 F) (Pi.single j 1)
  have p01 := h01 _ (e 0 1 (by decide)); have p02 := h01 _ (e 0 2 (by decide))
  have p03 := h01 _ (e 0 3 (by decide)); have p12 := h01 _ (e 1 2 (by decide))
  have p13 := h01 _ (e 1 3 (by decide)); have p23 := h01 _ (e 2 3 (by decide))
  have q01 := h23 _ (e 0 1 (by decide)); have q02 := h23 _ (e 0 2 (by decide))
  have q03 := h23 _ (e 0 3 (by decide)); have q12 := h23 _ (e 1 2 (by decide))
  have q13 := h23 _ (e 1 3 (by decide)); have q23 := h23 _ (e 2 3 (by decide))
  simp [hodgePsi, hodgeAlt, polarPart_dyadMatrix, Matrix.mul_apply,
    Fin.sum_univ_four] at p01 p02 p03 p12 p13 p23 q01 q02 q03 q12 q13 q23
  have P02 := p02.resolve_left hc; have P03 := p03.resolve_left hc
  have P12 := p12.resolve_left hc; have P13 := p13.resolve_left hc
  have Q02 := q02.resolve_left hc; have Q03 := q03.resolve_left hc
  have Q12 := q12.resolve_left hc; have Q13 := q13.resolve_left hc
  have ha : Y 0 2 * Y 1 3 + Y 0 3 * Y 1 2 ≠ 0 := by
    intro h0; apply hμ; rw [← p01]; linear_combination c * h0
  have hb : Y 2 0 * Y 3 1 + Y 2 1 * Y 3 0 ≠ 0 := by
    intro h0; apply hν; rw [← q23]; linear_combination c * h0
  have z (x a : F) (ha : a ≠ 0) (h : x * a = 0) : x = 0 := (mul_eq_zero.mp h).resolve_right ha
  refine ⟨z _ _ ha ?_, z _ _ ha ?_, z _ _ ha ?_, z _ _ ha ?_, z _ _ hb ?_, z _ _ hb ?_,
    z _ _ hb ?_, z _ _ hb ?_, by linear_combination p01, by linear_combination q23⟩
  · linear_combination (norm := char2_ring) Y 0 2 * P12 + Y 0 3 * P13
  · linear_combination (norm := char2_ring) Y 0 2 * P02 + Y 0 3 * P03
  · linear_combination (norm := char2_ring) Y 1 2 * P12 + Y 1 3 * P13
  · linear_combination (norm := char2_ring) Y 1 2 * P02 + Y 1 3 * P03
  · linear_combination (norm := char2_ring) Y 2 0 * Q03 + Y 2 1 * Q13
  · linear_combination (norm := char2_ring) Y 2 0 * Q02 + Y 2 1 * Q12
  · linear_combination (norm := char2_ring) Y 3 0 * Q03 + Y 3 1 * Q13
  · linear_combination (norm := char2_ring) Y 3 0 * Q02 + Y 3 1 * Q12

/-- The upper right and lower left blocks of the pairing matrix. -/
def upperRight (Y : Matrix (Fin 4) (Fin 4) F) : Matrix (Fin 2) (Fin 2) F :=
  !![Y 0 2, Y 0 3; Y 1 2, Y 1 3]

def lowerLeft (Y : Matrix (Fin 4) (Fin 4) F) : Matrix (Fin 2) (Fin 2) F :=
  !![Y 2 0, Y 2 1; Y 3 0, Y 3 1]

/-- A block antidiagonal pairing acts on mixed blocks by `X ↦ G Xᵀ H`. -/
theorem hodge_blockU (Y : Matrix (Fin 4) (Fin 4) F) (c : F)
    (h00 : Y 0 0 = 0) (h01 : Y 0 1 = 0) (h10 : Y 1 0 = 0) (h11 : Y 1 1 = 0)
    (h22 : Y 2 2 = 0) (h23 : Y 2 3 = 0) (h32 : Y 3 2 = 0) (h33 : Y 3 3 = 0)
    (M : Matrix (Fin 4) (Fin 4) F) :
    blockU (hodgePsi Y c M) =
      (c • (upperRight Y * swapJ)) * (blockU M)ᵀ * (swapJ * (lowerLeft Y)ᵀ) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [blockU, hodgePsi, hodgeAlt, upperRight, lowerLeft, swapJ, Matrix.mul_apply,
      Fin.sum_univ_four, Fin.sum_univ_two, h00, h01, h10, h11, h22, h23, h32, h33,
      Matrix.vecMul, dotProduct] <;> ring

theorem swapJ_det [CharP F 2] : (swapJ : Matrix (Fin 2) (Fin 2) F).det = 1 := by
  simp [swapJ, Matrix.det_fin_two]; char2_ring

end RegularSide

end OctonionRank

namespace OctonionRank.RegularSide

open Module Matrix

variable {F : Type*} [Field F]

/-- Two Hodge-paired smooth sides with the same mixed blocks: proportional diagonals and pure
entries, and the pairing acts on mixed blocks of alternating matrices by `X ↦ G Xᵀ H`. -/
theorem smooth_pair_cross [CharP F 2] [IsAlgClosed F] {s₁ s : RegularSide F}
    (hp : HodgePaired s₁ s) (h₁ : s₁.SmoothSide) (h : s.SmoothSide)
    (hsame : ∀ t, blockU (polarPart (s.dyad t)) = blockU (polarPart (s₁.dyad t))) :
    ∃ (μ ν : F) (G H : Matrix (Fin 2) (Fin 2) F), μ ≠ 0 ∧ ν ≠ 0 ∧ IsUnit G ∧ IsUnit H ∧
      G.det * H.det = μ * ν ∧
      (∀ t, s.dyad t 0 0 = μ * s₁.dyad t 0 0 ∧ s.dyad t 1 1 = μ * s₁.dyad t 1 1 ∧
        s.dyad t 2 2 = ν * s₁.dyad t 2 2 ∧ s.dyad t 3 3 = ν * s₁.dyad t 3 3) ∧
      ∀ v, blockU (s.A v) = G * (blockU (s₁.A v))ᵀ * H := by
  obtain ⟨μ, ν, hμ, hν, hd⟩ := pure_proportional h₁ h hsame
  obtain ⟨hα, Y, c, hY, hc, hA⟩ := hp
  have h01 : ∀ M, IsAltMatrix M → hodgePsi Y c M 0 1 = μ * M 0 1 := by
    intro M hM
    obtain ⟨v, rfl⟩ := s₁.onto M hM
    rw [← hA]
    exact entry_transfer hα 0 1 μ (fun t => (hd t).2.2.2.2.1) v
  have h23 : ∀ M, IsAltMatrix M → hodgePsi Y c M 2 3 = ν * M 2 3 := by
    intro M hM
    obtain ⟨v, rfl⟩ := s₁.onto M hM
    rw [← hA]
    exact entry_transfer hα 2 3 ν (fun t => (hd t).2.2.2.2.2) v
  obtain ⟨y00, y01, y10, y11, y22, y23, y32, y33, hμY, hνY⟩ :=
    hodge_block_structure Y c μ ν hc hμ hν h01 h23
  have hdet1 : (upperRight Y).det = Y 0 2 * Y 1 3 + Y 0 3 * Y 1 2 := by
    simp [upperRight, Matrix.det_fin_two]; char2_ring
  have hdet2 : (lowerLeft Y)ᵀ.det = Y 2 0 * Y 3 1 + Y 2 1 * Y 3 0 := by
    simp [lowerLeft, Matrix.det_fin_two]; char2_ring
  have hG : (c • (upperRight Y * swapJ)).det = c * μ := by
    rw [Matrix.det_smul, Matrix.det_mul, swapJ_det, hdet1, ← hμY]; simp; ring
  have hH : (swapJ * (lowerLeft Y)ᵀ).det = ν / c := by
    rw [Matrix.det_mul, swapJ_det, hdet2, ← hνY]; field_simp
  refine ⟨μ, ν, c • (upperRight Y * swapJ), swapJ * (lowerLeft Y)ᵀ, hμ, hν, ?_, ?_, ?_,
    fun t => ⟨(hd t).1, (hd t).2.1, (hd t).2.2.1, (hd t).2.2.2.1⟩, fun v => ?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det, hG]; exact (mul_ne_zero hc hμ).isUnit
  · rw [Matrix.isUnit_iff_isUnit_det, hH]; exact (div_ne_zero hν hc).isUnit
  · rw [hG, hH]; field_simp
  · rw [hA v]; exact hodge_blockU Y c y00 y01 y10 y11 y22 y23 y32 y33 _

end OctonionRank.RegularSide
