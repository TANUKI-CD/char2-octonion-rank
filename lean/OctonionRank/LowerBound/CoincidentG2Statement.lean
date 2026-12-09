import OctonionRank.LowerBound.CuspQuarticCore

/-! The normalized `G2` corner of the coincident-scroll case of `CuspCore`.  After a Möbius
normalization `τ₀ = 0` (which keeps every label parameter finite) the plus polar root `lB` is
proportional to the shared diagonal root `xB`, and the minus polar roots are
`mA = λ P xA + Q lA`, `mB = λ Q xB + P lA` with `P ≠ 0` (`P = 0` is the coincident scroll proper).
The proposition below states that this configuration is impossible. -/

namespace OctonionRank

/-- The normalized `G2` configuration of a `CuspCore` cannot occur. -/
def CuspG2NormalExcluded (F : Type*) [Field F] : Prop :=
  ∀ (D : CuspCore F) (lam P Q : F), lam ≠ 0 → P ≠ 0 → D.lB = lam • D.xB →
    D.mA = (lam * P) • D.xA + Q • D.lA → D.mB = (lam * Q) • D.xB + P • D.lA → False

end OctonionRank
