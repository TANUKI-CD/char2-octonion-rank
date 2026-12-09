import OctonionRank.LowerBound.SixWiseFlatDeletion

/-! Rescaling an input by a nonzero scalar does not change its active labels. -/

namespace OctonionRank

namespace SixWiseFlat

variable {F : Type*} [Field F]

theorem activeVectorLabels_smul {r : ℕ} (v : Fin r → Vec 8 F) {s : F} (hs : s ≠ 0)
    (x : Vec 8 F) : activeVectorLabels v (s • x) = activeVectorLabels v x := by
  ext t
  rw [mem_activeVectorLabels, mem_activeVectorLabels, dot_smul_right']
  exact ⟨fun h h' => h (by rw [h', mul_zero]), fun h h' => h ((mul_eq_zero.mp h').resolve_left hs)⟩

end SixWiseFlat

end OctonionRank
