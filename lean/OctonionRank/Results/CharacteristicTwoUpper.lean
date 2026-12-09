import OctonionRank.Results.F2

namespace OctonionRank

open scoped BigOperators
variable {F : Type*} [Field F] [CharP F 2]

/-! Transport the checked binary witness via the canonical ring map. -/

def characteristicTwoDecomposition :
    Decomposition (zornTensor : Tensor 8 8 8 F) 19 where
  a t i := ZMod.castHom (dvd_refl 2) F (f2Decomposition.a t i)
  b t j := ZMod.castHom (dvd_refl 2) F (f2Decomposition.b t j)
  c t o := ZMod.castHom (dvd_refl 2) F (f2Decomposition.c t o)
  coefficients i j o := by
    rw [← map_zornTensor (ZMod.castHom (dvd_refl 2) F) i j o,
      f2Decomposition.coefficients]
    simp only [map_sum, map_mul]

/-- The binary algorithm gives the upper bound over every field of characteristic two. -/
theorem rank_le_19_characteristicTwo :
    tensorRank (zornTensor : Tensor 8 8 8 F) ≤ 19 :=
  tensorRank_le characteristicTwoDecomposition

end OctonionRank
