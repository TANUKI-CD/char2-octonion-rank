import OctonionRank.LowerBound.SixCircuitComplete
import OctonionRank.LowerBound.SubspaceSupport

/-! Statements of the exclusions that are assembled into the rank-eighteen
contradiction. Each statement concerns the first coefficient family of an arbitrary
length-eighteen decomposition. The mode symmetries carry them to the other two families.
Each proposition is a target, and a proof of it is supplied by the corresponding module. -/

namespace OctonionRank

open Module

variable (F : Type*) [Field F]

/-- No totally singular four-dimensional input space retains exactly thirteen labels. -/
def ZornNoThirteenLabelSingularFour : Prop :=
  ∀ (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (W : Submodule F (Vec 8 F)),
    finrank F W = 4 → TotallySingular W → (subspaceSupport d.a W).card ≠ 13

/-- Every totally singular three-dimensional input space retains at least twelve labels. -/
def ZornSingularThreeUsesTwelve : Prop :=
  ∀ (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (W : Submodule F (Vec 8 F)),
    finrank F W = 3 → TotallySingular W → 12 ≤ (subspaceSupport d.a W).card

/-- Every four first coefficient vectors are linearly independent. -/
def ZornNoFourCircuit : Prop :=
  ∀ (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (S : Finset (Fin 18)),
    S.card = 4 → finrank F (labelSpan (F := F) d.a S) = 4

/-- Every five first coefficient vectors are linearly independent. -/
def ZornNoFiveCircuit : Prop :=
  ∀ (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (S : Finset (Fin 18)),
    S.card = 5 → finrank F (labelSpan (F := F) d.a S) = 5

/-- No six-label circuit of first coefficients has a totally singular annihilator. -/
def ZornNoSingularSixCircuit : Prop :=
  ∀ (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (S : Finset (Fin 18)),
    ZornSixLabelCircuit d.a S → ¬ TotallySingular (labelKernel d.a S)

/-- Six-wise independence of the coefficient vectors in all three modes is impossible. -/
def ZornSixWiseExcluded : Prop :=
  ∀ d : Decomposition (zornTensor : Tensor 8 8 8 F) 18,
    (∀ I : Finset (Fin 18), I.card = 6 →
      finrank F (labelSpan (F := F) d.a I) = 6 ∧
      finrank F (labelSpan (F := F) d.b I) = 6 ∧
      finrank F (labelSpan (F := F) d.c I) = 6) → False

/-- No ten first coefficient vectors span six dimensions with a polar-regular
two-dimensional annihilator, when all three modes are six-wise independent. -/
def ZornNoRegularTenFlat : Prop :=
  ∀ d : Decomposition (zornTensor : Tensor 8 8 8 F) 18,
    (∀ I : Finset (Fin 18), I.card = 6 →
      finrank F (labelSpan (F := F) d.a I) = 6 ∧
      finrank F (labelSpan (F := F) d.b I) = 6 ∧
      finrank F (labelSpan (F := F) d.c I) = 6) →
    ∀ T : Finset (Fin 18), T.card = 10 → finrank F (labelSpan (F := F) d.a T) = 6 →
      ZornPolarRegular (labelKernel d.a T) → False

end OctonionRank
