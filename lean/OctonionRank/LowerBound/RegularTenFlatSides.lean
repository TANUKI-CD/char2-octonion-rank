import OctonionRank.LowerBound.RegularTenFlatPolarClass

/-! The two off-diagonal sides of a regular ten-label flat as `RegularSide` data, and
nonvanishing of their factors under six-label independence. -/

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

theorem zornAltPlus_isAlt [CharP F 2] (v : Vec 6 F) : IsAltMatrix (zornAltPlus v) := by
  refine ⟨fun i => by fin_cases i <;> rfl, fun i j => ?_⟩
  fin_cases i <;> fin_cases j <;> simp [zornAltPlus, CharTwo.neg_eq]

theorem zornAltMinus_isAlt [CharP F 2] (v : Vec 6 F) : IsAltMatrix (zornAltMinus v) := by
  refine ⟨fun i => by fin_cases i <;> rfl, fun i j => ?_⟩
  fin_cases i <;> fin_cases j <;> simp [zornAltMinus, CharTwo.neg_eq]

theorem zornAltPlus_onto [CharP F 2] {M : Matrix (Fin 4) (Fin 4) F} (hM : IsAltMatrix M) :
    ∃ v, zornAltPlus v = M := by
  refine ⟨![M 2 3, M 1 3, M 1 2, M 0 1, M 0 2, M 0 3], ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [zornAltPlus, CharTwo.neg_eq, hM.1] <;>
    first | rfl | exact hM.2 _ _

theorem zornAltMinus_onto [CharP F 2] {M : Matrix (Fin 4) (Fin 4) F} (hM : IsAltMatrix M) :
    ∃ v, zornAltMinus v = M := by
  refine ⟨![M 0 1, M 0 2, M 0 3, M 2 3, M 1 3, M 1 2], ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [zornAltMinus, CharTwo.neg_eq, hM.1] <;>
    first | rfl | exact hM.2 _ _

/-- The upper-right side of the paired data. -/
def RegularPairedData.plusSide [CharP F 2] (P : RegularPairedData F) : RegularSide F where
  α := P.α
  x := P.x
  y := P.y
  A := zornAltPlus
  sum := P.plus
  alt := zornAltPlus_isAlt
  onto _ hM := zornAltPlus_onto hM
  six := P.six

/-- The lower-left side of the paired data. -/
def RegularPairedData.minusSide [CharP F 2] (P : RegularPairedData F) : RegularSide F where
  α := P.α
  x := P.x'
  y := P.y'
  A := zornAltMinus
  sum := P.minus
  alt := zornAltMinus_isAlt
  onto _ hM := zornAltMinus_onto hM
  six := P.six

end OctonionRank
