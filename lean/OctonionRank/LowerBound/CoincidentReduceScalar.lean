import OctonionRank.LowerBound.CoincidentReducePoly

/-! The scalar case analysis of the coincident-scroll condition.  In the basis
`(xA, xB, x3, y3)` let `a, b, p, q` be the coordinates of `lA, lB, mA, mB`.  The vanishing of the
cross product of `c₁(τ) = (τ², 1, 0, 0)`, `c₂(τ) = b + τ a`, `c₃(τ) = q + τ p` for every `τ` gives
three polynomial identities `e0, e2, e3`.  Writing `ā = (a₂, a₃)`, `b̄ = (b₂, b₃)`:
* `det(ā, b̄) ≠ 0`: `(p, q) = c (a, b)`;
* `ā ≠ 0`, `b̄ = μ ā`: either `(p, q) = c (a, b)` or the `G2` corner at the finite parameter `μ`;
* `ā = 0`, `b̄ ≠ 0`: either `(p, q) = c (a, b)` or the `G2` corner at `τ = ∞`;
* `ā = b̄ = 0`: then also `p̄ = q̄ = 0` (the degenerate plane case, treated with the labels). -/

namespace OctonionRank

variable {F : Type*} [Field F]

theorem prop_two {a2 a3 x2 x3 : F} (h : a2 ≠ 0 ∨ a3 ≠ 0) (hx : a3 * x2 = a2 * x3) :
    ∃ π : F, x2 = π * a2 ∧ x3 = π * a3 := by
  rcases h with h | h
  · refine ⟨x2 / a2, by rw [div_mul_cancel₀ _ h], ?_⟩
    rw [div_mul_eq_mul_div, eq_div_iff h]
    linear_combination -hx
  · refine ⟨x3 / a3, ?_, by rw [div_mul_cancel₀ _ h]⟩
    rw [div_mul_eq_mul_div, eq_div_iff h]
    linear_combination hx

variable [Infinite F] {a0 a1 a2 a3 b0 b1 b2 b3 p0 p1 p2 p3 q0 q1 q2 q3 : F}

/-- The proportional (coincident) conclusion in coordinates. -/
def CoordProp (a0 a1 a2 a3 b0 b1 b2 b3 p0 p1 p2 p3 q0 q1 q2 q3 : F) : Prop :=
  ∃ c : F, p0 = c * a0 ∧ p1 = c * a1 ∧ p2 = c * a2 ∧ p3 = c * a3 ∧
    q0 = c * b0 ∧ q1 = c * b1 ∧ q2 = c * b2 ∧ q3 = c * b3

theorem caseA (hΔ : a2 * b3 - a3 * b2 ≠ 0)
    (e0 : ∀ τ : F, (b3 + τ * a3) * (q2 + τ * p2) - (b2 + τ * a2) * (q3 + τ * p3) = 0)
    (e3 : ∀ τ : F, (b2 + τ * a2) * (q0 + τ * p0 - τ ^ 2 * (q1 + τ * p1)) -
      (q2 + τ * p2) * (b0 + τ * a0 - τ ^ 2 * (b1 + τ * a1)) = 0) :
    CoordProp a0 a1 a2 a3 b0 b1 b2 b3 p0 p1 p2 p3 q0 q1 q2 q3 := by
  obtain ⟨k0, k1, k2, -, -⟩ := coeffs_zero (c0 := b3 * q2 - b2 * q3)
    (c1 := b3 * p2 + a3 * q2 - b2 * p3 - a2 * q3) (c2 := a3 * p2 - a2 * p3) (c3 := 0) (c4 := 0)
    (fun τ => by linear_combination e0 τ)
  set c := (p2 * b3 - p3 * b2) / (a2 * b3 - a3 * b2)
  have hp2 : p2 = c * a2 := by
    rw [div_mul_eq_mul_div, eq_div_iff hΔ]; linear_combination (-b2) * k2
  have hp3 : p3 = c * a3 := by
    rw [div_mul_eq_mul_div, eq_div_iff hΔ]; linear_combination (-b3) * k2
  have hq2 : q2 = c * b2 := by
    rw [div_mul_eq_mul_div, eq_div_iff hΔ]; linear_combination a2 * k0 - b2 * k1
  have hq3 : q3 = c * b3 := by
    rw [div_mul_eq_mul_div, eq_div_iff hΔ]; linear_combination a3 * k0 - b3 * k1
  have hab2 : a2 ≠ 0 ∨ b2 ≠ 0 := by
    by_contra h
    push Not at h
    apply hΔ
    rw [h.1, h.2]; ring
  obtain ⟨d0, d1, d2, d3, -⟩ := lin_cancel (α := a2) (β := b2) hab2 (c0 := q0 - c * b0)
    (c1 := p0 - c * a0) (c2 := -(q1 - c * b1)) (c3 := -(p1 - c * a1)) (c4 := 0)
    (fun τ => by have := e3 τ; rw [hp2, hq2] at this; linear_combination this)
  exact ⟨c, by linear_combination d1, by linear_combination -d3, hp2, hp3,
    by linear_combination d0, by linear_combination -d2, hq2, hq3⟩

theorem caseD (ha : ¬ (a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0)) (h2 : a2 = 0) (h3 : a3 = 0)
    (hb2 : b2 = 0) (hb3 : b3 = 0)
    (e2 : ∀ τ : F, (q3 + τ * p3) * (b0 + τ * a0 - τ ^ 2 * (b1 + τ * a1)) -
      (b3 + τ * a3) * (q0 + τ * p0 - τ ^ 2 * (q1 + τ * p1)) = 0)
    (e3 : ∀ τ : F, (b2 + τ * a2) * (q0 + τ * p0 - τ ^ 2 * (q1 + τ * p1)) -
      (q2 + τ * p2) * (b0 + τ * a0 - τ ^ 2 * (b1 + τ * a1)) = 0) :
    p2 = 0 ∧ p3 = 0 ∧ q2 = 0 ∧ q3 = 0 := by
  subst h2 h3 hb2 hb3
  have hΦ : ∀ x y : F, (∀ τ : F, (y + τ * x) * (b0 + τ * a0 - τ ^ 2 * (b1 + τ * a1)) = 0) →
      x = 0 ∧ y = 0 := by
    intro x y h
    by_contra hxy
    have hxy' : x ≠ 0 ∨ y ≠ 0 := by tauto
    obtain ⟨-, k1, -, k3, -⟩ := lin_cancel hxy' (c0 := b0) (c1 := a0) (c2 := -b1) (c3 := -a1)
      (c4 := 0) (fun τ => by linear_combination h τ)
    exact ha ⟨k1, by linear_combination -k3, rfl, rfl⟩
  obtain ⟨hp2, hq2⟩ := hΦ p2 q2 fun τ => by linear_combination -e3 τ
  obtain ⟨hp3, hq3⟩ := hΦ p3 q3 fun τ => by linear_combination e2 τ
  exact ⟨hp2, hp3, hq2, hq3⟩

/-- The `G2` corner at a finite parameter `μ`, in coordinates. -/
def CoordG2 (a0 a1 a2 a3 b0 b1 b2 b3 p0 p1 p2 p3 q0 q1 q2 q3 : F) : Prop :=
  ∃ μ lam P Q : F, lam ≠ 0 ∧ P ≠ 0 ∧
    b0 + μ * a0 = lam * μ ^ 2 ∧ b1 + μ * a1 = lam ∧ b2 + μ * a2 = 0 ∧ b3 + μ * a3 = 0 ∧
    p0 = lam * P + Q * a0 ∧ p1 = Q * a1 ∧ p2 = Q * a2 ∧ p3 = Q * a3 ∧
    q0 + μ * p0 = lam * Q * μ ^ 2 + P * a0 ∧ q1 + μ * p1 = lam * Q + P * a1 ∧
    q2 + μ * p2 = P * a2 ∧ q3 + μ * p3 = P * a3

/-- The `G2` corner at `τ = ∞`, in coordinates. -/
def CoordG2Inf (a0 a1 a2 a3 b0 b1 b2 b3 p0 p1 p2 p3 q0 q1 q2 q3 : F) : Prop :=
  ∃ lam P Q : F, lam ≠ 0 ∧ Q ≠ 0 ∧ a0 = lam ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0 ∧
    p0 = lam * P + Q * b0 ∧ p1 = Q * b1 ∧ p2 = Q * b2 ∧ p3 = Q * b3 ∧
    q0 = P * b0 ∧ q1 = lam * Q + P * b1 ∧ q2 = P * b2 ∧ q3 = P * b3

variable [CharP F 2]

theorem caseB (hΔ : a2 * b3 - a3 * b2 = 0) (ha' : a2 ≠ 0 ∨ a3 ≠ 0)
    (hab : ∀ ν : F, ¬ (b0 + ν * a0 = 0 ∧ b1 + ν * a1 = 0 ∧ b2 + ν * a2 = 0 ∧ b3 + ν * a3 = 0))
    (e0 : ∀ τ : F, (b3 + τ * a3) * (q2 + τ * p2) - (b2 + τ * a2) * (q3 + τ * p3) = 0)
    (e2 : ∀ τ : F, (q3 + τ * p3) * (b0 + τ * a0 - τ ^ 2 * (b1 + τ * a1)) -
      (b3 + τ * a3) * (q0 + τ * p0 - τ ^ 2 * (q1 + τ * p1)) = 0)
    (e3 : ∀ τ : F, (b2 + τ * a2) * (q0 + τ * p0 - τ ^ 2 * (q1 + τ * p1)) -
      (q2 + τ * p2) * (b0 + τ * a0 - τ ^ 2 * (b1 + τ * a1)) = 0) :
    CoordProp a0 a1 a2 a3 b0 b1 b2 b3 p0 p1 p2 p3 q0 q1 q2 q3 ∨
      CoordG2 a0 a1 a2 a3 b0 b1 b2 b3 p0 p1 p2 p3 q0 q1 q2 q3 := by
  have two := two_eq_zero_field (F := F)
  obtain ⟨μ, hb2, hb3⟩ := prop_two ha' (x2 := b2) (x3 := b3) (by linear_combination -hΔ)
  obtain ⟨l0, l1, -, -, -⟩ := lin_cancel (α := 1) (β := μ) (Or.inl one_ne_zero)
    (c0 := a3 * q2 - a2 * q3) (c1 := a3 * p2 - a2 * p3) (c2 := 0) (c3 := 0) (c4 := 0)
    (fun τ => by have := e0 τ; rw [hb2, hb3] at this; linear_combination this)
  obtain ⟨π, hp2, hp3⟩ := prop_two ha' (x2 := p2) (x3 := p3) (by linear_combination l1)
  obtain ⟨ρ, hq2, hq3⟩ := prop_two ha' (x2 := q2) (x3 := q3) (by linear_combination l0)
  have hG : ∀ τ : F, (ρ + τ * π) * (b0 + τ * a0 - τ ^ 2 * (b1 + τ * a1)) -
      (μ + τ) * (q0 + τ * p0 - τ ^ 2 * (q1 + τ * p1)) = 0 := by
    intro τ
    rcases ha' with h | h
    · have := e3 τ
      rw [hb2, hq2, hp2] at this
      exact (mul_eq_zero.mp (show a2 * ((ρ + τ * π) * (b0 + τ * a0 - τ ^ 2 * (b1 + τ * a1)) -
        (μ + τ) * (q0 + τ * p0 - τ ^ 2 * (q1 + τ * p1))) = 0 by
          linear_combination -this)).resolve_left h
    · have := e2 τ
      rw [hb3, hq3, hp3] at this
      exact (mul_eq_zero.mp (show a3 * ((ρ + τ * π) * (b0 + τ * a0 - τ ^ 2 * (b1 + τ * a1)) -
        (μ + τ) * (q0 + τ * p0 - τ ^ 2 * (q1 + τ * p1))) = 0 by
          linear_combination this)).resolve_left h
  obtain ⟨g0, g1, g2, g3, g4⟩ := coeffs_zero (c0 := b0 * ρ - μ * q0)
    (c1 := a0 * ρ + b0 * π - μ * p0 - q0) (c2 := a0 * π - b1 * ρ + μ * q1 - p0)
    (c3 := -a1 * ρ - b1 * π + μ * p1 + q1) (c4 := -a1 * π + p1)
    (fun τ => by linear_combination hG τ)
  have hGμ : (ρ + μ * π) * (b0 + μ * a0 - μ ^ 2 * (b1 + μ * a1)) = 0 := by
    linear_combination hG μ + μ * (q0 + μ * p0 - μ ^ 2 * (q1 + μ * p1)) * two
  by_cases hP : ρ + μ * π = 0
  · left
    obtain ⟨d0, d1, d2, d3, -⟩ := lin_cancel (α := 1) (β := μ) (Or.inl one_ne_zero)
      (c0 := π * b0 - q0) (c1 := π * a0 - p0) (c2 := -(π * b1 - q1)) (c3 := -(π * a1 - p1))
      (c4 := 0) (fun τ => by
        linear_combination hG τ - (b0 + τ * a0 - τ ^ 2 * (b1 + τ * a1)) * hP +
          μ * π * (b0 + τ * a0 - τ ^ 2 * (b1 + τ * a1)) * two)
    exact ⟨π, by linear_combination -d1, by linear_combination d3, hp2, hp3,
      by linear_combination -d0, by linear_combination d2,
      by linear_combination hq2 - π * hb2 + a2 * hP - μ * π * a2 * two,
      by linear_combination hq3 - π * hb3 + a3 * hP - μ * π * a3 * two⟩
  · right
    have hΦμ := (mul_eq_zero.mp hGμ).resolve_left hP
    refine ⟨μ, b1 + μ * a1, ρ + μ * π, π, ?_, hP, by linear_combination hΦμ, rfl,
      by linear_combination hb2 + μ * a2 * two, by linear_combination hb3 + μ * a3 * two,
      by linear_combination -g2 + μ * g3 - μ ^ 2 * g4 + (-a1 * μ ^ 2 * π - b1 * ρ) * two,
      by linear_combination g4, hp2, hp3,
      by linear_combination -g1 + π * hΦμ + (-a0 * μ * π) * two,
      by linear_combination g3 + (-a1 * μ * π) * two,
      by rw [hq2, hp2]; ring, by rw [hq3, hp3]; ring⟩
    intro h0
    apply hab μ
    refine ⟨by linear_combination hΦμ + μ ^ 2 * h0, h0, by linear_combination hb2 + μ * a2 * two,
      by linear_combination hb3 + μ * a3 * two⟩

theorem caseC (ha : ¬ (a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0)) (h2 : a2 = 0) (h3 : a3 = 0)
    (hb' : b2 ≠ 0 ∨ b3 ≠ 0)
    (e0 : ∀ τ : F, (b3 + τ * a3) * (q2 + τ * p2) - (b2 + τ * a2) * (q3 + τ * p3) = 0)
    (e2 : ∀ τ : F, (q3 + τ * p3) * (b0 + τ * a0 - τ ^ 2 * (b1 + τ * a1)) -
      (b3 + τ * a3) * (q0 + τ * p0 - τ ^ 2 * (q1 + τ * p1)) = 0)
    (e3 : ∀ τ : F, (b2 + τ * a2) * (q0 + τ * p0 - τ ^ 2 * (q1 + τ * p1)) -
      (q2 + τ * p2) * (b0 + τ * a0 - τ ^ 2 * (b1 + τ * a1)) = 0) :
    CoordProp a0 a1 a2 a3 b0 b1 b2 b3 p0 p1 p2 p3 q0 q1 q2 q3 ∨
      CoordG2Inf a0 a1 a2 a3 b0 b1 b2 b3 p0 p1 p2 p3 q0 q1 q2 q3 := by
  subst h2 h3
  have two := two_eq_zero_field (F := F)
  obtain ⟨l0, l1, -, -, -⟩ := coeffs_zero (c0 := b3 * q2 - b2 * q3) (c1 := b3 * p2 - b2 * p3)
    (c2 := 0) (c3 := 0) (c4 := 0) (fun τ => by linear_combination e0 τ)
  obtain ⟨π, hp2, hp3⟩ := prop_two hb' (x2 := p2) (x3 := p3) (by linear_combination l1)
  obtain ⟨ρ, hq2, hq3⟩ := prop_two hb' (x2 := q2) (x3 := q3) (by linear_combination l0)
  have hH : ∀ τ : F, (ρ + τ * π) * (b0 + τ * a0 - τ ^ 2 * (b1 + τ * a1)) -
      (q0 + τ * p0 - τ ^ 2 * (q1 + τ * p1)) = 0 := by
    intro τ
    rcases hb' with h | h
    · have := e3 τ
      rw [hq2, hp2] at this
      exact (mul_eq_zero.mp (show b2 * ((ρ + τ * π) * (b0 + τ * a0 - τ ^ 2 * (b1 + τ * a1)) -
        (q0 + τ * p0 - τ ^ 2 * (q1 + τ * p1))) = 0 by
          linear_combination -this)).resolve_left h
    · have := e2 τ
      rw [hq3, hp3] at this
      exact (mul_eq_zero.mp (show b3 * ((ρ + τ * π) * (b0 + τ * a0 - τ ^ 2 * (b1 + τ * a1)) -
        (q0 + τ * p0 - τ ^ 2 * (q1 + τ * p1))) = 0 by
          linear_combination this)).resolve_left h
  obtain ⟨g0, g1, g2, g3, g4⟩ := coeffs_zero (c0 := b0 * ρ - q0) (c1 := a0 * ρ + b0 * π - p0)
    (c2 := a0 * π - b1 * ρ + q1) (c3 := -a1 * ρ - b1 * π + p1) (c4 := -a1 * π)
    (fun τ => by linear_combination hH τ)
  by_cases hπ : π = 0
  · left
    subst hπ
    exact ⟨ρ, by linear_combination -g1, by linear_combination g3, by rw [hp2]; ring,
      by rw [hp3]; ring, by linear_combination -g0, by linear_combination g2, hq2, hq3⟩
  · right
    have ha1 : a1 = 0 := by
      have : a1 * π = 0 := by linear_combination -g4
      exact (mul_eq_zero.mp this).resolve_right hπ
    subst ha1
    refine ⟨a0, ρ, π, fun h0 => ha ⟨h0, rfl, rfl, rfl⟩, hπ, rfl, rfl, rfl, rfl,
      by linear_combination -g1, by linear_combination g3, hp2, hp3,
      by linear_combination -g0, by linear_combination g2 - a0 * π * two, hq2, hq3⟩

/-- The full scalar case analysis. -/
theorem coord_cases (ha : ¬ (a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0))
    (hab : ∀ ν : F, ¬ (b0 + ν * a0 = 0 ∧ b1 + ν * a1 = 0 ∧ b2 + ν * a2 = 0 ∧ b3 + ν * a3 = 0))
    (e0 : ∀ τ : F, (b3 + τ * a3) * (q2 + τ * p2) - (b2 + τ * a2) * (q3 + τ * p3) = 0)
    (e2 : ∀ τ : F, (q3 + τ * p3) * (b0 + τ * a0 - τ ^ 2 * (b1 + τ * a1)) -
      (b3 + τ * a3) * (q0 + τ * p0 - τ ^ 2 * (q1 + τ * p1)) = 0)
    (e3 : ∀ τ : F, (b2 + τ * a2) * (q0 + τ * p0 - τ ^ 2 * (q1 + τ * p1)) -
      (q2 + τ * p2) * (b0 + τ * a0 - τ ^ 2 * (b1 + τ * a1)) = 0) :
    CoordProp a0 a1 a2 a3 b0 b1 b2 b3 p0 p1 p2 p3 q0 q1 q2 q3 ∨
      (a2 = 0 ∧ a3 = 0 ∧ b2 = 0 ∧ b3 = 0 ∧ p2 = 0 ∧ p3 = 0 ∧ q2 = 0 ∧ q3 = 0) ∨
      CoordG2 a0 a1 a2 a3 b0 b1 b2 b3 p0 p1 p2 p3 q0 q1 q2 q3 ∨
      CoordG2Inf a0 a1 a2 a3 b0 b1 b2 b3 p0 p1 p2 p3 q0 q1 q2 q3 := by
  by_cases hΔ : a2 * b3 - a3 * b2 = 0
  · by_cases ha' : a2 = 0 ∧ a3 = 0
    · by_cases hb' : b2 = 0 ∧ b3 = 0
      · obtain ⟨k2, k3, k2', k3'⟩ := caseD ha ha'.1 ha'.2 hb'.1 hb'.2 e2 e3
        exact Or.inr (Or.inl ⟨ha'.1, ha'.2, hb'.1, hb'.2, k2, k3, k2', k3'⟩)
      · have hb'' : b2 ≠ 0 ∨ b3 ≠ 0 := by tauto
        rcases caseC ha ha'.1 ha'.2 hb'' e0 e2 e3 with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr h))
    · have ha'' : a2 ≠ 0 ∨ a3 ≠ 0 := by tauto
      rcases caseB hΔ ha'' hab e0 e2 e3 with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inl (caseA hΔ e0 e3)

end OctonionRank
