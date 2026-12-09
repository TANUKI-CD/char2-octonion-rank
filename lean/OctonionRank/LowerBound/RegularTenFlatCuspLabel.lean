import OctonionRank.LowerBound.RegularTenFlatCuspMixed

/-! Pointwise facts at a single label for the terminal argument: expansion in dual frames,
nonvanishing of a factor against a covector basis, and the row/column proportionality
`(ξ₀ · y, ξ₁ · y) ∥ (1, τ²)` forced by a cuspidal side form. -/

namespace OctonionRank

open Module Polynomial

variable {F : Type*} [Field F]

/-- Expansion of a vector in a frame with a dual frame. -/
theorem dual_expand (v θ : Fin 4 → Vec 4 F) (hd : ∀ i j, dot (θ i) (v j) = if i = j then 1 else 0)
    (u : Vec 4 F) : u = ∑ k, dot (θ k) u • v k := by
  set d := u - ∑ k, dot (θ k) u • v k with hdd
  have hθd : ∀ i, dot (θ i) d = 0 := by
    intro i
    rw [hdd]
    have : dot (θ i) (u - ∑ k, dot (θ k) u • v k) =
        dot (θ i) u - ∑ k, dot (θ k) u * dot (θ i) (v k) := by
      rw [← dot_sum_smul]; simp only [dot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    rw [this]
    simp [hd]
  have hθ : LinearIndependent F θ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have := congrArg (fun z => dot z (v i)) hc
    have e : dot (∑ k, c k • θ k) (v i) = ∑ k, c k * dot (θ k) (v i) := by
      rw [dot_comm', dot_sum_smul]; simp only [dot_comm']
    rw [e] at this
    simp only [hd, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      if_true] at this
    simpa [dot] using this
  have hd0 : d = 0 := by
    funext j
    let b := basisOfLinearIndependentOfCardEqFinrank hθ
      (by rw [Fintype.card_fin, Module.finrank_fintype_fun_eq_card, Fintype.card_fin])
    have hj : (Pi.single j 1 : Vec 4 F) = ∑ k, b.repr (Pi.single j 1) k • θ k := by
      conv_lhs => rw [← b.sum_repr (Pi.single j 1)]
      simp [b]
    have : dot (Pi.single j 1) d = 0 := by
      rw [hj, dot_comm', dot_sum_smul]
      apply Finset.sum_eq_zero; intro k _
      rw [dot_comm', hθd k, mul_zero]
    rw [dot_comm', dot_single_right] at this
    simpa using this
  rw [hdd] at hd0
  exact (sub_eq_zero.mp hd0)

/-- A vector killed by three independent covectors annihilating `a` and by a covector
`χ` with `χ · a = 1` vanishes. -/
theorem eq_zero_of_killed {ξ : Fin 3 → Vec 4 F} (hξ : LinearIndependent F ξ) {a χ : Vec 4 F}
    (hperp : ∀ j, dot (ξ j) a = 0) (hχ : dot χ a = 1) {x : Vec 4 F}
    (hx : ∀ j, dot (ξ j) x = 0) (hxχ : dot χ x = 0) : x = 0 := by
  by_contra hne
  let R : Matrix (Fin 4) (Fin 4) F := Matrix.of ![ξ 0, ξ 1, ξ 2, χ]
  have hR : R.mulVec x = 0 := by
    funext i; fin_cases i
    exacts [hx 0, hx 1, hx 2, hxχ]
  obtain ⟨c, hc, hvec⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr
    (Matrix.exists_mulVec_eq_zero_iff.mp ⟨x, hne, hR⟩)
  have hrel : c 0 • ξ 0 + c 1 • ξ 1 + c 2 • ξ 2 + c 3 • χ = 0 := by
    funext k
    have := congrFun hvec k
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_four, R, Matrix.of_apply] at this
    simpa using this
  have h3 : c 3 = 0 := by
    have := congrArg (fun z => dot z a) hrel
    simp only [dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum] at this
    have e0 := hperp 0; have e1 := hperp 1; have e2 := hperp 2
    simp only [dot] at e0 e1 e2 hχ
    rw [e0, e1, e2, hχ] at this
    simpa using this
  rw [h3, zero_smul, add_zero] at hrel
  have hz := Fintype.linearIndependent_iff.mp hξ ![c 0, c 1, c 2] (by
    simpa [Fin.sum_univ_three] using hrel)
  apply hc
  funext i; fin_cases i
  exacts [hz 0, hz 1, hz 2, h3]

/-- Row proportionality at a label: the `ξ₀, ξ₁` pairings of the second factor are in the
ratio `1 : τ²`, provided the first factor is nonzero. -/
theorem cusp_row {ξ : Fin 3 → Vec 4 F} (hξ : LinearIndependent F ξ) {a χ : Vec 4 F}
    (hperp : ∀ j, dot (ξ j) a = 0) (hχ : dot χ a = 1) {x y : Vec 4 F} (hx : x ≠ 0)
    (lam τ : F) (g ℓ : Fin 3 → F) (hg : g 1 = τ ^ 2 * g 0) (hℓ : ℓ 1 = τ * ℓ 0)
    (hgram : ∀ i j, dot (ξ i) x * dot (ξ j) y = lam ^ 2 * (g i * g j))
    (hpolar : ∀ i, dot (ξ i) x * dot χ y + dot χ x * dot (ξ i) y = lam ^ 2 * ℓ i ^ 2) :
    dot (ξ 1) y = τ ^ 2 * dot (ξ 0) y := by
  by_cases hex : ∃ i, dot (ξ i) x ≠ 0
  · obtain ⟨i, hi⟩ := hex
    have e0 := hgram i 0
    have e1 := hgram i 1
    rw [hg] at e1
    apply mul_left_cancel₀ hi
    rw [e1]; linear_combination (-τ ^ 2) * e0
  · push_neg at hex
    have hχx : dot χ x ≠ 0 := fun h0 => hx (eq_zero_of_killed hξ hperp hχ hex h0)
    have p0 := hpolar 0
    have p1 := hpolar 1
    rw [hex 0, zero_mul, zero_add] at p0
    rw [hex 1, zero_mul, zero_add, hℓ] at p1
    apply mul_left_cancel₀ hχx
    rw [p1]; linear_combination (-τ ^ 2) * p0

end OctonionRank
