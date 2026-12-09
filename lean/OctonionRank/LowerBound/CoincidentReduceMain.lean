import OctonionRank.LowerBound.CoincidentReduceScalar
import OctonionRank.LowerBound.CoincidentReduceDimTwo
import OctonionRank.LowerBound.CoincidentReduceMobius
import OctonionRank.LowerBound.CoincidentG2Main

/-! The coincident-scroll case of `CuspCore` is impossible.  Writing `lA, lB, mA, mB` in the basis
`(xA, xB, x3, y3)`, the condition `cross3 (c₁ τ) (c₂ τ) (c₃ τ) = 0` for all `τ` leaves three
possibilities (`coincident_cases`): the minus pencil is a multiple of the plus pencil
(`coincident_scroll_false`), or the `G2` corner at a finite parameter `μ` or at `τ = ∞`.  A Möbius
change of the `(A, B)` basis (`τ ↦ τ + μ`, resp. `τ ↦ 1/(τ + s)` with `s` avoiding the label
parameters) moves the `G2` point to `τ = 0` keeping every label parameter finite, where
`CuspCore.g2_normal_false` applies. -/

namespace OctonionRank

open Matrix

variable {F : Type*} [Field F]

section Split

variable [CharP F 2]

theorem split_p1 {X Y L Mv τ : F} (h1 : Y + τ ^ 2 * X = 0) (h2 : Mv + τ * L = 0) :
    X * Mv ^ 2 = Y * L ^ 2 := by
  linear_combination -L ^ 2 * h1 + X * (Mv - τ * L) * h2 +
    L ^ 2 * X * τ ^ 2 * two_eq_zero_field (F := F)

theorem split_p3 {X Y L Mv Z S τ : F} (h1 : Y + τ ^ 2 * X = 0) (h2 : Mv + τ * L = 0)
    (hs : X * S ^ 2 = Z * L ^ 2) : Y * S ^ 2 = Z * Mv ^ 2 := by
  linear_combination S ^ 2 * h1 - τ ^ 2 * hs - Z * (Mv + τ * L) * h2 +
    L * Mv * Z * τ * two_eq_zero_field (F := F)

end Split

namespace CuspCore

variable (D : CuspCore F)

/-- Proportional minus and plus pencils are excluded by the coincident-scroll lemma. -/
theorem prop_false [CharP F 2] {c : F} (hmA : D.mA = c • D.lA) (hmB : D.mB = c • D.lB) : False := by
  have hc : c ≠ 0 := by
    intro h0
    apply D.indepL'.ne_zero 0
    simp [hmA, h0]
  have hd : ∀ (u : Vec 4 F) t, dot (c • u) (D.r t) = c * dot u (D.r t) :=
    fun u t => dot_smul_left' c u _
  refine coincident_scroll_false D.r D.four D.xA D.xB D.x3 D.y3 D.lA D.lB D.l3 D.m3 c hc D.indepM
    D.indepL (fun t => split_p1 (D.par1 t) (D.par2 t)) D.splitP
    (fun t => split_p3 (D.par1 t) (D.par2 t) (D.splitP t)) (fun t => ?_) (fun t => ?_)
  · have := D.splitM t
    rw [hmA, hd] at this
    exact this
  · have h3 := D.par3 t
    have hs := D.splitM t
    rw [hmA, hmB, hd, hd] at h3
    rw [hmA, hd] at hs
    exact split_p3 (D.par1 t) h3 hs

/-- The three cases of the coincident-scroll condition. -/
theorem coincident_cases [CharP F 2] [Infinite F] (h : D.Coincident) :
    (∃ c : F, D.mA = c • D.lA ∧ D.mB = c • D.lB) ∨
    (∃ μ lam P Q : F, lam ≠ 0 ∧ P ≠ 0 ∧ D.lB + μ • D.lA = lam • (D.xB + μ ^ 2 • D.xA) ∧
      D.mA = (lam * P) • D.xA + Q • D.lA ∧
      D.mB + μ • D.mA = (lam * Q) • (D.xB + μ ^ 2 • D.xA) + P • D.lA) ∨
    (∃ lam P Q : F, lam ≠ 0 ∧ Q ≠ 0 ∧ D.lA = lam • D.xA ∧
      D.mA = (lam * P) • D.xA + Q • D.lB ∧ D.mB = (lam * Q) • D.xB + P • D.lB) := by
  have hM : (Matrix.of ![D.xA, D.xB, D.x3, D.y3]).det ≠ 0 := det_of_indep D.indepM
  obtain ⟨a, ha⟩ := exists_coords hM D.lA
  obtain ⟨b, hb⟩ := exists_coords hM D.lB
  obtain ⟨p, hp⟩ := exists_coords hM D.mA
  obtain ⟨q, hq⟩ := exists_coords hM D.mB
  have hc : ∀ τ : F, cross3 ![τ ^ 2, 1, 0, 0] (b + τ • a) (q + τ • p) = 0 := by
    intro τ
    apply cross3_coords_zero hM
    have hU : (![τ ^ 2, 1, 0, 0] : Fin 4 → F) ᵥ* Matrix.of ![D.xA, D.xB, D.x3, D.y3] = D.c1 τ := by
      rw [vecMul_four]; funext i; simp [CuspCore.c1]; ring
    have hV : (b + τ • a) ᵥ* Matrix.of ![D.xA, D.xB, D.x3, D.y3] = D.c2 τ := by
      rw [add_vecMul, smul_vecMul, hb, ha]; funext i; simp [CuspCore.c2]
    have hW : (q + τ • p) ᵥ* Matrix.of ![D.xA, D.xB, D.x3, D.y3] = D.c3 τ := by
      rw [add_vecMul, smul_vecMul, hq, hp]; funext i; simp [CuspCore.c3]
    rw [hU, hV, hW]
    exact h τ
  rw [vecMul_four] at ha hb hp hq
  have e0 : ∀ τ : F, (b 3 + τ * a 3) * (q 2 + τ * p 2) - (b 2 + τ * a 2) * (q 3 + τ * p 3) = 0 := by
    intro τ
    have := congrFun (hc τ) 0
    simp only [cross3, Matrix.cons_val, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] at this
    linear_combination this
  have e2 : ∀ τ : F, (q 3 + τ * p 3) * (b 0 + τ * a 0 - τ ^ 2 * (b 1 + τ * a 1)) -
      (b 3 + τ * a 3) * (q 0 + τ * p 0 - τ ^ 2 * (q 1 + τ * p 1)) = 0 := by
    intro τ
    have := congrFun (hc τ) 2
    simp only [cross3, Matrix.cons_val, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] at this
    linear_combination this
  have e3 : ∀ τ : F, (b 2 + τ * a 2) * (q 0 + τ * p 0 - τ ^ 2 * (q 1 + τ * p 1)) -
      (q 2 + τ * p 2) * (b 0 + τ * a 0 - τ ^ 2 * (b 1 + τ * a 1)) = 0 := by
    intro τ
    have := congrFun (hc τ) 3
    simp only [cross3, Matrix.cons_val, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] at this
    linear_combination this
  have ha0 : ¬ (a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 0 ∧ a 3 = 0) := by
    rintro ⟨h0, h1, h2, h3⟩
    apply D.indepL.ne_zero 0
    simp only [Matrix.cons_val_zero]
    rw [← ha, h0, h1, h2, h3]
    simp
  have hab : ∀ ν : F, ¬ (b 0 + ν * a 0 = 0 ∧ b 1 + ν * a 1 = 0 ∧ b 2 + ν * a 2 = 0 ∧
      b 3 + ν * a 3 = 0) := by
    rintro ν ⟨h0, h1, h2, h3⟩
    have := Fintype.linearIndependent_iff.mp D.indepL ![ν, 1, 0] (by
      rw [Fin.sum_univ_three]
      simp only [Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [← ha, ← hb]
      funext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      linear_combination D.xA j * h0 + D.xB j * h1 + D.x3 j * h2 + D.y3 j * h3)
    simpa using this 1
  rcases coord_cases ha0 hab e0 e2 e3 with hP | hD | hG | hI
  · obtain ⟨c, h0, h1, h2, h3, k0, k1, k2, k3⟩ := hP
    left
    refine ⟨c, ?_, ?_⟩
    · rw [← hp, ← ha]
      funext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [h0, h1, h2, h3]; ring
    · rw [← hq, ← hb]
      funext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [k0, k1, k2, k3]; ring
  · obtain ⟨h2, h3, k2, k3, l2, l3, m2, m3⟩ := hD
    left
    refine D.plane_prop (a0 := a 0) (a1 := a 1) (b0 := b 0) (b1 := b 1) (p0 := p 0) (p1 := p 1)
      (q0 := q 0) (q1 := q 1) ?_ ?_ ?_ ?_
    · rw [← ha, h2, h3]; simp
    · rw [← hb, k2, k3]; simp
    · rw [← hp, l2, l3]; simp
    · rw [← hq, m2, m3]; simp
  · obtain ⟨μ, lam, P, Q, hl, hP, r0, r1, r2, r3, s0, s1, s2, s3, t0, t1, t2, t3⟩ := hG
    right; left
    refine ⟨μ, lam, P, Q, hl, hP, ?_, ?_, ?_⟩
    · rw [← ha, ← hb]
      funext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination D.xA j * r0 + D.xB j * r1 + D.x3 j * r2 + D.y3 j * r3
    · rw [← hp, ← ha]
      funext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination D.xA j * s0 + D.xB j * s1 + D.x3 j * s2 + D.y3 j * s3
    · rw [← hq, ← hp, ← ha]
      funext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination D.xA j * t0 + D.xB j * t1 + D.x3 j * t2 + D.y3 j * t3
  · obtain ⟨lam, P, Q, hl, hQ, r0, r1, r2, r3, s0, s1, s2, s3, t0, t1, t2, t3⟩ := hI
    right; right
    refine ⟨lam, P, Q, hl, hQ, ?_, ?_, ?_⟩
    · rw [← ha]
      funext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination D.xA j * r0 + D.xB j * r1 + D.x3 j * r2 + D.y3 j * r3
    · rw [← hp, ← hb]
      funext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination D.xA j * s0 + D.xB j * s1 + D.x3 j * s2 + D.y3 j * s3
    · rw [← hq, ← hb]
      funext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination D.xA j * t0 + D.xB j * t1 + D.x3 j * t2 + D.y3 j * t3

/-- The coincident-scroll case is impossible, given the normalized `G2` exclusion. -/
theorem coincident_false_of_g2 [CharP F 2] [Infinite F] (hG2 : CuspG2NormalExcluded F)
    (h : D.Coincident) : False := by
  classical
  have two := two_eq_zero_field (F := F)
  rcases D.coincident_cases h with ⟨c, h1, h2⟩ | ⟨μ, lam, P, Q, hl, hP, r1, r2, r3⟩ |
      ⟨lam, P, Q, hl, hQ, r1, r2, r3⟩
  · exact D.prop_false h1 h2
  · refine hG2 (D.mobius 1 0 μ 1 (by simp) (fun t => by simp)) lam P Q hl hP ?_ ?_ ?_
    · funext j
      have := congrFun r1 j
      simp only [CuspCore.mobius, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
      linear_combination this
    · funext j
      have := congrFun r2 j
      simp only [CuspCore.mobius, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
      linear_combination this
    · funext j
      have := congrFun r3 j
      simp only [CuspCore.mobius, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
      linear_combination this
  · obtain ⟨s0, hs0⟩ := Infinite.exists_notMem_finset (Finset.univ.image D.τ)
    have hτ : ∀ t, 1 * D.τ t + -s0 ≠ 0 := by
      intro t h0
      apply hs0
      rw [Finset.mem_image]
      exact ⟨t, Finset.mem_univ _, by linear_combination h0⟩
    refine hG2 (D.mobius 0 1 1 (-s0) (by simp) hτ) lam Q (P + -s0 * Q) hl hQ ?_ ?_ ?_
    · funext j
      have := congrFun r1 j
      simp only [CuspCore.mobius, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
      linear_combination this
    · funext j
      have k1 := congrFun r1 j
      have k2 := congrFun r2 j
      have k3 := congrFun r3 j
      simp only [CuspCore.mobius, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at k1 k2 k3 ⊢
      linear_combination -s0 * k2 + k3 - (P + -s0 * Q) * (-s0) * k1 +
        (-lam * Q * s0 ^ 2 * D.xA j) * two
    · funext j
      have k1 := congrFun r1 j
      have k2 := congrFun r2 j
      simp only [CuspCore.mobius, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at k1 k2 ⊢
      linear_combination k2 - Q * (-s0) * k1 + (lam * s0 * Q * D.xA j) * two

/-- **The coincident-scroll case of the cuspidal normal form is impossible.** -/
theorem coincident_false [CharP F 2] [IsAlgClosed F] (h : D.Coincident) : False :=
  D.coincident_false_of_g2 cuspG2_normal_excluded h

end CuspCore

end OctonionRank
