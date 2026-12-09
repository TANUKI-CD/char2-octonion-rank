import OctonionRank.LowerBound.CuspQuarticBridgeHodge

/-! Input of the bridge: the two common factors `a` (plus) and `b` (minus) with `a · b = 0`,
side frames on both sides, and a vector `w` with `b · w = 1`.  Consequences:
* the side identities at the level of the Zorn six-space;
* the Hodge relation `X(γ₋a, γ₋ψ) = X(γ₊b, γ₊ν_ψ)` with `ν_ψ = cross3 w a ψ`;
* kernel vectors `K₊, K₋` of the two diagonal-root images;
* an element `v` whose `X v` kills all diagonal-root pairs of both sides lies in
  `V_Z = {v | zornAltPlus v = a ∧ u, u · b = 0}`, a space of dimension at most two. -/

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

/-- The input data of the bridge. -/
structure BridgeIn [CharP F 2] [IsAlgClosed F] (P : RegularPairedData F) where
  a : Vec 4 F
  b : Vec 4 F
  ha : a ≠ 0
  hb : b ≠ 0
  hab : dot a b = 0
  hker : ∀ v, P.X v = 0 → ∃ u, dot u b = 0 ∧ zornAltPlus v = wedge a u
  QP : SideFrame P P.plusSide a
  QM : SideFrame P P.minusSide b
  w : Vec 4 F
  hbw : dot b w = 1
  hcfP : ∀ t, PairIndependent (P.x t) (P.y t) → a ∈ Submodule.span F {P.x t, P.y t}
  hcfM : ∀ t, PairIndependent (P.x' t) (P.y' t) → b ∈ Submodule.span F {P.x' t, P.y' t}
  hpolP : finrank F P.plusSide.polarSpan = 3
  hpolM : finrank F P.minusSide.polarSpan = 3

namespace BridgeIn

variable [CharP F 2] [IsAlgClosed F] {P : RegularPairedData F} (B : BridgeIn P)

theorem hba : dot B.b B.a = 0 := by rw [dot_comm']; exact B.hab

/-- The plus side identity on the six-space. -/
theorem xP (v : Vec 6 F) {φ ψ : Vec 4 F} (hφ : dot φ B.a = 0) (hψ : dot ψ B.a = 0) :
    bil (zornAltPlus v) φ ψ = bil (P.X v) (B.QP.γ φ) (B.QP.γ ψ) := by
  have h := P.plusSide.bil_A v φ ψ
  change bil (zornAltPlus v) φ ψ = _ at h
  rw [h, P.bil_X]
  exact Finset.sum_congr rfl fun t _ => by rw [B.QP.hγ φ ψ hφ hψ t]; rfl

theorem xM (v : Vec 6 F) {φ ψ : Vec 4 F} (hφ : dot φ B.b = 0) (hψ : dot ψ B.b = 0) :
    bil (zornAltMinus v) φ ψ = bil (P.X v) (B.QM.γ φ) (B.QM.γ ψ) := by
  have h := P.minusSide.bil_A v φ ψ
  change bil (zornAltMinus v) φ ψ = _ at h
  rw [h, P.bil_X]
  exact Finset.sum_congr rfl fun t _ => by rw [B.QM.hγ φ ψ hφ hψ t]; rfl

/-- The Hodge partner of a minus covector. -/
def ν (ψ : Vec 4 F) : Vec 4 F := cross3 B.w B.a ψ

theorem ν_perp (ψ : Vec 4 F) : dot (B.ν ψ) B.a = 0 := by
  rw [dot_comm']; exact pair_cross_mid B.w B.a ψ

theorem ν_lin (ψ ψ' : Vec 4 F) (c d : F) : B.ν (c • ψ + d • ψ') = c • B.ν ψ + d • B.ν ψ' := by
  funext k; simp only [ν, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  fin_cases k <;> simp [cross3] <;> ring

/-- The Hodge relation on the six-space. -/
theorem hodgeX (v : Vec 6 F) {ψ : Vec 4 F} (hψ : dot ψ B.b = 0) :
    bil (P.X v) (B.QM.γ B.a) (B.QM.γ ψ) = bil (P.X v) (B.QP.γ B.b) (B.QP.γ (B.ν ψ)) := by
  rw [← B.xM v B.hab hψ, ← B.xP v B.hba (B.ν_perp ψ)]
  exact hodge_partner v B.a ψ B.b B.w B.hba (by rw [dot_comm']; exact hψ) B.hbw

/-- The label-level Hodge quadric. -/
theorem hodge_label {ψ : Vec 4 F} (hψ : dot ψ B.b = 0) :
    ∃ c : Vec 4 F, ∀ t, dot (B.QM.γ B.a) (P.r t) * dot (B.QM.γ ψ) (P.r t) +
      dot (B.QP.γ B.b) (P.r t) * dot (B.QP.γ (B.ν ψ)) (P.r t) + dot c (P.r t) ^ 2 = 0 := by
  have hrel : ∀ v : Vec 6 F, ∑ t, (dot (B.QM.γ B.a) (P.r t) * dot (B.QM.γ ψ) (P.r t) +
      dot (B.QP.γ B.b) (P.r t) * dot (B.QP.γ (B.ν ψ)) (P.r t)) * dot (P.α t) v = 0 := by
    intro v
    have h := B.hodgeX v hψ
    rw [P.bil_X, P.bil_X] at h
    simp only [add_mul, Finset.sum_add_distrib]
    rw [show (∑ t, dot (B.QM.γ B.a) (P.r t) * dot (B.QM.γ ψ) (P.r t) * dot (P.α t) v) =
      ∑ t, dot (P.α t) v * (dot (B.QM.γ B.a) (P.r t) * dot (B.QM.γ ψ) (P.r t)) from
      Finset.sum_congr rfl fun _ _ => by ring, h]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero; intro t _
    linear_combination (dot (P.α t) v * (dot (B.QP.γ B.b) (P.r t) *
      dot (B.QP.γ (B.ν ψ)) (P.r t))) * (CharP.cast_eq_zero F 2 : ((2 : ℕ) : F) = 0)
  obtain ⟨c, hc⟩ := P.exists_w_coeff _ hrel
  refine ⟨vecSqrt c, fun t => ?_⟩
  rw [hc t]
  have : dot (vecSqrt c) (P.r t) ^ 2 = dot c (P.w t) := by
    rw [dot_vecSqrt_sq, dot]; exact Finset.sum_congr rfl fun k _ => by rw [P.r_sq]
  rw [this]
  linear_combination dot c (P.w t) * (CharP.cast_eq_zero F 2 : ((2 : ℕ) : F) = 0)

end BridgeIn

end OctonionRank
