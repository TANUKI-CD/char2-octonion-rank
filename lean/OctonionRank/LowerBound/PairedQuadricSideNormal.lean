import OctonionRank.LowerBound.PairedQuadricNormalForm

/-! A side with four-dimensional polar span and irreducible Pfaffian is congruent to a side
whose polar parts are all of smooth type or all of cone type. -/

namespace OctonionRank

open Module Matrix RegularSide

variable {F : Type*} [Field F]

namespace RegularSide

variable (s : RegularSide F)

theorem exists_side_normal_form [CharP F 2] [IsAlgClosed F] (h4 : finrank F s.polarSpan = 4)
    (hirr : ∀ l₁ l₂ : Matrix (Fin 4) (Fin 4) F →ₗ[F] F,
      ¬ ∀ M ∈ s.polarSpan, altPf M = l₁ M * l₂ M) :
    ∃ (Z : Matrix (Fin 4) (Fin 4) F) (hZ : IsUnit Z),
      (∀ t, SmoothPolar (polarPart ((s.congr Z hZ).dyad t))) ∨
      (∀ t, ConePolar (polarPart ((s.congr Z hZ).dyad t))) := by
  obtain ⟨Z, hZ, h⟩ := exists_polar_normal_form s.polarSpan s.polarSpan_le_alt h4 hirr
  refine ⟨Z, hZ, ?_⟩
  have hmem (t : Fin 10) : polarPart (s.dyad t) ∈ s.polarSpan := Submodule.subset_span ⟨t, rfl⟩
  rcases h with h | h
  · left; intro t; rw [s.congr_polarPart Z hZ]; exact h _ (hmem t)
  · right; intro t; rw [s.congr_polarPart Z hZ]; exact h _ (hmem t)

end RegularSide

end OctonionRank
