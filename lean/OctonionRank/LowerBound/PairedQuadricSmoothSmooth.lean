import OctonionRank.LowerBound.PairedQuadricSmoothPairCore
import OctonionRank.LowerBound.PairedQuadricSmoothSS4c
import OctonionRank.LowerBound.SmoothDiagUnitMain
import OctonionRank.LowerBound.SmoothJordanMain

/-! Two Hodge-paired sides cannot both be of smooth type. -/

namespace OctonionRank

open Module Matrix RegularSide

variable {F : Type*} [Field F]

/-- The core data of a pair of Hodge-paired smooth sides cannot exist. -/
theorem SmoothPairCore.false [CharP F 2] [IsAlgClosed F] (K : SmoothPairCore F) : False := by
  obtain ⟨K', hG, hH⟩ := K.exists_normal
  rcases hH with ⟨δ, hδ⟩ | ⟨t, t', htt, hH⟩ | ⟨σ, hσ, hH⟩
  · exact K'.false_of_scalar hG δ hδ
  · by_cases h1 : t * t' = 1
    · exact K'.false_of_diag_unit hG t t' htt h1 hH
    · exact K'.false_of_diag_nonunit hG t t' htt h1 hH
  · exact K'.false_of_jordan hG σ hσ hH

namespace RegularSide

/-- Two Hodge-paired sides in smooth normal form are impossible. -/
theorem smooth_smooth_pair_false [CharP F 2] [IsAlgClosed F] {s₁ s₂ : RegularSide F}
    (hp : HodgePaired s₁ s₂) (h₁ : s₁.SmoothSide) (h₂ : s₂.SmoothSide) : False := by
  obtain ⟨K⟩ := smooth_pair_core hp h₁ h₂
  exact K.false

end RegularSide

end OctonionRank
