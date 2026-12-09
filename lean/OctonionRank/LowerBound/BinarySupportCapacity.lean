import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card

namespace OctonionRank

/-- Nonzero binary vectors whose support is contained in one block of a
partition of the coordinates. Different values of class indicate
different blocks. -/
def binarySupportInOneBlock (n : ℕ) (classes : Fin n → Fin n) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun v =>
    (∃ i, v i = true) ∧ ∀ i j, v i = true → v j = true → classes i = classes j

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem binary_support_three_block_bound :
    ∀ classes : Fin 3 → Fin 3, (∃ i j, classes i ≠ classes j) →
      (binarySupportInOneBlock 3 classes).card ≤ 4 := by
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem binary_support_four_block_bound :
    ∀ classes : Fin 4 → Fin 4, (∃ i j, classes i ≠ classes j) →
      (binarySupportInOneBlock 4 classes).card ≤ 8 ∧
        ((binarySupportInOneBlock 4 classes).card = 8 →
          ∃ i, ((binarySupportInOneBlock 4 classes).filter fun v => v i = false).card = 7) := by
  decide

end OctonionRank
