import OctonionRank.LowerBound.RegularTenFlatNonzero

/-! The remaining stages of the regular ten-label flat exclusion and their assembly.
After the reduction to the canonical frame, the independence of the projected dyads, and
the polar classification, each off-diagonal side is of one of three types: all squares,
a three-dimensional polar span with a common vector, or a four-dimensional polar span
with irreducible Pfaffian. The three propositions below exclude, respectively, a side of
square type, a side of four-dimensional type, and two sides of common-factor type. -/

namespace OctonionRank

open Module

variable (F : Type*) [Field F]

/-- No side of a canonical regular ten-label flat has only square labels. -/
def RegularTenFlatNoSquareSide [CharP F 2] : Prop :=
  ∀ (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (T : Finset (Fin 18))
    (h : ZornRegularTenFlatCanonical d T),
    ¬ (∀ t, RegularSide.polarPart ((regularTenFlatPairedData h).plusSide.dyad t) = 0) ∧
    ¬ (∀ t, RegularSide.polarPart ((regularTenFlatPairedData h).minusSide.dyad t) = 0)

/-- No side of a canonical regular ten-label flat has a four-dimensional polar span with
irreducible Pfaffian. -/
def RegularTenFlatNoFourDimSide [CharP F 2] : Prop :=
  ∀ (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (T : Finset (Fin 18))
    (h : ZornRegularTenFlatCanonical d T),
    (finrank F (regularTenFlatPairedData h).plusSide.polarSpan = 4 →
      (∀ l₁ l₂ : Matrix (Fin 4) (Fin 4) F →ₗ[F] F,
        ¬ ∀ M ∈ (regularTenFlatPairedData h).plusSide.polarSpan, altPf M = l₁ M * l₂ M) → False) ∧
    (finrank F (regularTenFlatPairedData h).minusSide.polarSpan = 4 →
      (∀ l₁ l₂ : Matrix (Fin 4) (Fin 4) F →ₗ[F] F,
        ¬ ∀ M ∈ (regularTenFlatPairedData h).minusSide.polarSpan, altPf M = l₁ M * l₂ M) → False)

/-- The polar span of a side is three-dimensional and all nonsquare polar planes share a
common vector. -/
def RegularSide.CommonFactor (s : RegularSide F) : Prop :=
  finrank F s.polarSpan = 3 ∧ ∃ a : Vec 4 F, a ≠ 0 ∧
    ∀ t, PairIndependent (s.x t) (s.y t) → a ∈ Submodule.span F {s.x t, s.y t}

/-- The two sides of a canonical regular ten-label flat are not both of common-factor
type. -/
def RegularTenFlatNoCommonFactorPair [CharP F 2] : Prop :=
  ∀ (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (T : Finset (Fin 18))
    (h : ZornRegularTenFlatCanonical d T),
    (regularTenFlatPairedData h).plusSide.CommonFactor F →
    (regularTenFlatPairedData h).minusSide.CommonFactor F → False

variable {F}

/-- Assembly of the regular ten-label flat exclusion from the three remaining stages. -/
theorem zorn_no_regular_ten_flat_of_stages [CharP F 2] [IsAlgClosed F]
    (h1 : RegularTenFlatNoSquareSide F) (h2 : RegularTenFlatNoFourDimSide F)
    (h3 : RegularTenFlatNoCommonFactorPair F) : ZornNoRegularTenFlat F := by
  apply zorn_no_regular_ten_flat_of_canonical
  intro d T h
  let P := regularTenFlatPairedData h
  have hfac := regularTenFlat_factors_ne_zero h
  have hxp : ∀ t, P.plusSide.x t ≠ 0 := fun t => (hfac t).1
  have hyp : ∀ t, P.plusSide.y t ≠ 0 := fun t => (hfac t).2.1
  have hxm : ∀ t, P.minusSide.x t ≠ 0 := fun t => (hfac t).2.2.1
  have hym : ∀ t, P.minusSide.y t ≠ 0 := fun t => (hfac t).2.2.2
  have hip := P.plusSide.dyad_linearIndependent hxp hyp
  have him := P.minusSide.dyad_linearIndependent hxm hym
  obtain ⟨hsqp, hsqm⟩ := h1 d T h
  obtain ⟨h4p, h4m⟩ := h2 d T h
  rcases P.plusSide.polar_classification hip hxp hyp with hp | hp | hp
  · exact hsqp hp
  · rcases P.minusSide.polar_classification him hxm hym with hm | hm | hm
    · exact hsqm hm
    · exact h3 d T h hp hm
    · exact h4m hm.1 hm.2
  · exact h4p hp.1 hp.2

end OctonionRank
