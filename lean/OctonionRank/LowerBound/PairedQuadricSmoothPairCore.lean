import OctonionRank.LowerBound.PairedQuadricSmoothCoreDef

/-! Reduction of a pair of Hodge-paired smooth sides to `SmoothPairCore`. -/

namespace OctonionRank

open Module Matrix RegularSide

variable {F : Type*} [Field F]

namespace RegularSide

/-- Row and column indices of the mixed block. -/
def pIdx : Fin 2 → Fin 4 := ![0, 1]
def qIdx : Fin 2 → Fin 4 := ![2, 3]

theorem blockU_apply' (M : Matrix (Fin 4) (Fin 4) F) (k l : Fin 2) :
    blockU M k l = M (pIdx k) (qIdx l) := by
  fin_cases k <;> fin_cases l <;> rfl

/-- The mixed block of a dyad of smooth type is a multiple of the mixed block of its polar
part. -/
theorem cross_coeff [CharP F 2] (s : RegularSide F) (h : s.SmoothSide) (t : Fin 10) :
    ∃ r : F, blockU (s.dyad t) = r • blockU (polarPart (s.dyad t)) := by
  have h01 := (h.smooth t).1
  have h23 := (h.smooth t).2
  simp only [polarPart_apply, dyad] at h01 h23
  have hP : ∀ a b : Fin 2, s.x t (pIdx a) * s.y t (pIdx b) + s.x t (pIdx b) * s.y t (pIdx a) = 0 := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [pIdx] <;>
      first | char2_ring | linear_combination h01 | linear_combination (norm := char2_ring) h01
  have hQ : ∀ a b : Fin 2, s.x t (qIdx a) * s.y t (qIdx b) + s.x t (qIdx b) * s.y t (qIdx a) = 0 := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [qIdx] <;>
      first | char2_ring | linear_combination h23 | linear_combination (norm := char2_ring) h23
  have key : ∀ i j k l : Fin 2,
      blockU (s.dyad t) k l * blockU (polarPart (s.dyad t)) i j =
        blockU (s.dyad t) i j * blockU (polarPart (s.dyad t)) k l := by
    intro i j k l
    simp only [blockU_apply', polarPart_apply, dyad]
    linear_combination (norm := char2_ring) (s.y t (qIdx l) * s.x t (qIdx j)) * hP k i +
      (s.x t (pIdx i) * s.y t (pIdx k)) * hQ l j
  have hne : blockU (polarPart (s.dyad t)) ≠ 0 := h.nodes.u_ne t
  obtain ⟨i, j, hij⟩ : ∃ i j, blockU (polarPart (s.dyad t)) i j ≠ 0 := by
    by_contra hc; push Not at hc; exact hne (by ext i j; exact hc i j)
  refine ⟨blockU (s.dyad t) i j / blockU (polarPart (s.dyad t)) i j, ?_⟩
  ext k l
  simp only [Matrix.smul_apply, smul_eq_mul]
  rw [div_mul_eq_mul_div, eq_div_iff hij]
  exact key i j k l

/-- Combination of the nodes with weights. -/
def combNodes (u : Fin 10 → Matrix (Fin 2) (Fin 2) F) (w : Fin 10 → F) :
    (Fin 10 → F) →ₗ[F] Matrix (Fin 2) (Fin 2) F where
  toFun c := ∑ t, (c t * w t) • u t
  map_add' a b := by simp [add_mul, add_smul, Finset.sum_add_distrib]
  map_smul' a b := by simp [Finset.smul_sum, smul_smul, mul_assoc]

/-- The twisted transposition `X ↦ G Xᵀ H`. -/
def tLin (G H : Matrix (Fin 2) (Fin 2) F) : Matrix (Fin 2) (Fin 2) F →ₗ[F] Matrix (Fin 2) (Fin 2) F where
  toFun X := G * Xᵀ * H
  map_add' X Y := by simp [Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' a X := by simp [Matrix.transpose_smul]

theorem blockU_combSig (s : RegularSide F) (c : Fin 10 → F) :
    blockU (s.combSig c) = ∑ t, c t • blockU (s.dyad t) := by
  change blockULin (s.combSig c) = _
  simp only [combSig, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul]
  rfl

/-- Reduction of two Hodge-paired smooth sides to the normalized core data. -/
theorem smooth_pair_core [CharP F 2] [IsAlgClosed F] {s₁ s₂ : RegularSide F}
    (hp : HodgePaired s₁ s₂) (h₁ : s₁.SmoothSide) (h₂ : s₂.SmoothSide) :
    Nonempty (SmoothPairCore F) := by
  classical
  obtain ⟨Z, hZ, hp', h, hsame⟩ := exists_common_nodes hp h₁ h₂
  set s := s₂.congr Z hZ with hs
  obtain ⟨μ, ν, G, H, hμ, hν, hG, hH, hGH, hd, hT⟩ := smooth_pair_cross hp' h₁ h hsame
  set N := h₁.nodes with hN
  have hNu : ∀ t, N.u t = blockU (polarPart (s₁.dyad t)) := fun t => rfl
  choose r hr using fun t => cross_coeff s₁ h₁ t
  choose r' hr' using fun t => cross_coeff s h t
  have hr1 : ∀ t, blockU (s₁.dyad t) = r t • N.u t := hr
  have hr2 : ∀ t, blockU (s.dyad t) = r' t • N.u t := fun t => by rw [hr' t, hsame]; rfl
  -- the relation on mixed blocks
  have hrel : ∀ c : Fin 10 → F, ∑ t, c t • N.u t = 0 →
      combNodes N.u r' c = tLin G H (combNodes N.u r c) := by
    intro c hc
    have hpol : polarPart (s₁.combSig c) = 0 := by
      have : polarPart (s₁.combSig c) = embedSmooth (∑ t, c t • N.u t) := by
        simp only [combSig, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul]
        apply Finset.sum_congr rfl; intro t _; congr 1
        exact (embedSmooth_blockU (polar_isAlt s₁ t) (h₁.smooth t)).symm
      rw [this, hc, map_zero]
    have halt := s₁.alt_of_polar_zero_four h₁.ind h₁.four (s₁.combSig_mem_dyadSpan c) hpol
    obtain ⟨v, hv⟩ := s₁.exists_coef_of_alt h₁.ind c halt
    have e1 : s₁.A v = s₁.combSig c := by
      rw [s₁.A_eq_sum]; simp only [combSig, LinearMap.coe_mk, AddHom.coe_mk, hv]
    have e2 : s.A v = s.combSig c := by
      rw [s.A_eq_sum]; simp only [combSig, LinearMap.coe_mk, AddHom.coe_mk, hp'.1, hv]
    have := hT v
    rw [e1, e2, blockU_combSig, blockU_combSig] at this
    simp only [hr1, hr2, smul_smul] at this
    simp only [combNodes, tLin, LinearMap.coe_mk, AddHom.coe_mk]
    exact this
  obtain ⟨D, hD⟩ := exists_factor_of_ker_le (combNodes N.u 1)
    (combNodes N.u r' - tLin G H ∘ₗ combNodes N.u r) (fun c hc => by
      have hc' : ∑ t, c t • N.u t = 0 := by simpa [combNodes] using hc
      rw [LinearMap.sub_apply, LinearMap.comp_apply, hrel c hc', sub_self])
  have hdyad : ∀ (s : RegularSide F) t (a b : Fin 4),
      s.dyad t a a * s.dyad t b b = s.dyad t a b * s.dyad t b a := by
    intro s t a b; simp only [dyad]; ring
  have hLP : ∀ t (i : Fin 2), N.LP (N.u t) i = s₁.dyad t (pIdx i) (pIdx i) := by
    intro t i
    have := h₁.exists_LP.choose_spec t
    change N.LP (N.u t) = _ at this
    rw [this]; fin_cases i <;> rfl
  have hLQ : ∀ t (j : Fin 2), N.LQ (N.u t) j = s₁.dyad t (qIdx j) (qIdx j) := by
    intro t j
    have := h₁.exists_LQ.choose_spec t
    change N.LQ (N.u t) = _ at this
    rw [this]; fin_cases j <;> rfl
  have hcross1 : ∀ t i j, s₁.dyad t (pIdx i) (qIdx j) = r t * N.u t i j := by
    intro t i j
    have := congrFun (congrFun (hr1 t) i) j
    rwa [blockU_apply'] at this
  have hcross2 : ∀ t i j, s.dyad t (pIdx i) (qIdx j) = r' t * N.u t i j := by
    intro t i j
    have := congrFun (congrFun (hr2 t) i) j
    rwa [blockU_apply'] at this
  have hpol1 : ∀ t i j, N.u t i j = s₁.dyad t (pIdx i) (qIdx j) + s₁.dyad t (qIdx j) (pIdx i) := by
    intro t i j; rw [hNu, blockU_apply', polarPart_apply]
  have hpol2 : ∀ t i j, N.u t i j = s.dyad t (pIdx i) (qIdx j) + s.dyad t (qIdx j) (pIdx i) := by
    intro t i j; rw [hNu, ← hsame, blockU_apply', polarPart_apply]
  have hsq1 : ∀ t i j, s₁.dyad t (pIdx i) (pIdx i) * s₁.dyad t (qIdx j) (qIdx j) =
      (r t ^ 2 + r t) * N.u t i j ^ 2 := by
    intro t i j
    have e := hdyad s₁ t (pIdx i) (qIdx j)
    have c1 := hcross1 t i j
    have p1 := hpol1 t i j
    rw [e, c1]
    have : s₁.dyad t (qIdx j) (pIdx i) = N.u t i j + r t * N.u t i j := by
      linear_combination (norm := char2_ring) p1 - c1
    rw [this]; ring
  refine ⟨⟨N, G, H, hG, hH, D, r, r', fun t => ?_, fun t i j => ?_, fun t => ?_, fun X => ?_⟩⟩
  · have := hD (Pi.single t 1)
    have e1 : combNodes N.u 1 (Pi.single t 1) = N.u t := by
      simp [combNodes, Pi.single_apply]
    have e2 : combNodes N.u r' (Pi.single t 1) = r' t • N.u t := by
      simp [combNodes, Pi.single_apply]
    have e3 : combNodes N.u r (Pi.single t 1) = r t • N.u t := by
      simp [combNodes, Pi.single_apply]
    rw [e1, LinearMap.sub_apply, LinearMap.comp_apply, e2, e3] at this
    rw [this]
    simp only [tLin, LinearMap.coe_mk, AddHom.coe_mk, Matrix.transpose_smul, Matrix.mul_smul,
      Matrix.smul_mul, sub_eq_add_neg, ← neg_smul, CharTwo.neg_eq]
  · rw [hLP, hLQ, hsq1]
  · obtain ⟨i, j, hij⟩ : ∃ i j, N.u t i j ≠ 0 := by
      by_contra hc; push Not at hc; exact N.u_ne t (by ext i j; exact hc i j)
    obtain ⟨d0, d1, d2, d3⟩ := hd t
    have hPd : s.dyad t (pIdx i) (pIdx i) = μ * s₁.dyad t (pIdx i) (pIdx i) := by
      fin_cases i; exacts [d0, d1]
    have hQd : s.dyad t (qIdx j) (qIdx j) = ν * s₁.dyad t (qIdx j) (qIdx j) := by
      fin_cases j; exacts [d2, d3]
    have e := hdyad s t (pIdx i) (qIdx j)
    have c2 := hcross2 t i j
    have p2 := hpol2 t i j
    have h1 := hsq1 t i j
    have : (r' t ^ 2 + r' t - G.det * H.det * (r t ^ 2 + r t)) * N.u t i j ^ 2 = 0 := by
      rw [hGH]
      have q : s.dyad t (qIdx j) (pIdx i) = N.u t i j + r' t * N.u t i j := by
        linear_combination (norm := char2_ring) p2 - c2
      rw [hPd, hQd, c2, q] at e
      linear_combination (norm := char2_ring) e + μ * ν * h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right (pow_ne_zero 2 hij))
  · have hX : IsAltMatrix (embedSmooth X) := by
      refine ⟨fun i => ?_, fun i j => ?_⟩
      · fin_cases i <;> rfl
      · fin_cases i <;> fin_cases j <;> rfl
    obtain ⟨v, hv⟩ := s₁.onto _ hX
    refine ⟨fun t => dot (s₁.α t) v, ?_, ?_⟩
    · have h0 : polarPart (s₁.A v) = 0 := polarPart_alt (s₁.alt v)
      rw [s₁.A_eq_sum, map_sum] at h0
      have := congrArg blockU h0
      change blockULin (∑ t, _) = blockULin 0 at this
      rw [map_sum, map_zero] at this
      simp only [map_smul] at this
      exact this
    · have := congrArg blockU hv
      have hbX : blockU (embedSmooth X) = X := by
        ext i j; fin_cases i <;> fin_cases j <;> rfl
      rw [s₁.A_eq_sum, hbX] at this
      change blockULin (∑ t, _) = _ at this
      simp only [map_sum, map_smul] at this
      rw [← this]
      apply Finset.sum_congr rfl; intro t _
      change _ = _ • blockU (s₁.dyad t)
      rw [hr1, smul_smul]

end RegularSide

end OctonionRank
