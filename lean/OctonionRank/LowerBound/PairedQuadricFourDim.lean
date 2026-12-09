import OctonionRank.LowerBound.PairedQuadricConeCF
import OctonionRank.LowerBound.PairedQuadricSmoothCone
import OctonionRank.LowerBound.ConePairMain

/-! The four-dimensional side exclusion for a general Hodge-paired pair, given the
smooth–smooth exclusion: a side with four-dimensional polar span and irreducible Pfaffian
cannot be Hodge-paired with a side that is not entirely of square type. -/

namespace OctonionRank

open Module Matrix RegularSide

variable {F : Type*} [Field F]

namespace RegularSide

/-- After the side normal form, a side with four-dimensional irreducible polar span is smooth
or a cone. -/
theorem exists_smooth_or_cone [CharP F 2] [IsAlgClosed F] {s : RegularSide F}
    (hind : LinearIndependent F s.dyad) (hx : ∀ t, s.x t ≠ 0) (hy : ∀ t, s.y t ≠ 0)
    (h4 : finrank F s.polarSpan = 4)
    (hirr : ∀ l₁ l₂ : Matrix (Fin 4) (Fin 4) F →ₗ[F] F,
      ¬ ∀ M ∈ s.polarSpan, altPf M = l₁ M * l₂ M) :
    ∃ (Z : Matrix (Fin 4) (Fin 4) F) (hZ : IsUnit Z),
      (s.congr Z hZ).SmoothSide ∨ (s.congr Z hZ).ConeSide := by
  obtain ⟨Z, hZ, h⟩ := s.exists_side_normal_form h4 hirr
  have hind' := s.congr_linearIndependent_of Z hZ hind
  have hx' := s.congr_x_ne_zero Z hZ hx
  have hy' := s.congr_y_ne_zero Z hZ hy
  have h4' : finrank F (s.congr Z hZ).polarSpan = 4 := by
    rw [s.congr_polarSpan_finrank]; exact h4
  refine ⟨Z, hZ, ?_⟩
  rcases h with h | h
  · exact Or.inl ⟨hind', hx', hy', h4', h⟩
  · exact Or.inr ⟨hind', hx', hy', h4', h⟩

/-- The four-dimensional exclusion for Hodge-paired sides, assuming the smooth–smooth case. -/
theorem four_dim_pair_false_of [CharP F 2] [IsAlgClosed F]
    (hss : ∀ s₁ s₂ : RegularSide F, HodgePaired s₁ s₂ → s₁.SmoothSide → s₂.SmoothSide → False)
    {s₁ s₂ : RegularSide F} (hp : HodgePaired s₁ s₂)
    (hind₁ : LinearIndependent F s₁.dyad) (hind₂ : LinearIndependent F s₂.dyad)
    (hx₁ : ∀ t, s₁.x t ≠ 0) (hy₁ : ∀ t, s₁.y t ≠ 0) (hx₂ : ∀ t, s₂.x t ≠ 0)
    (hy₂ : ∀ t, s₂.y t ≠ 0) (h4 : finrank F s₁.polarSpan = 4)
    (hirr : ∀ l₁ l₂ : Matrix (Fin 4) (Fin 4) F →ₗ[F] F,
      ¬ ∀ M ∈ s₁.polarSpan, altPf M = l₁ M * l₂ M)
    (hsq₂ : ¬ ∀ t, polarPart (s₂.dyad t) = 0) : False := by
  obtain ⟨Z₁, hZ₁, h₁⟩ := exists_smooth_or_cone hind₁ hx₁ hy₁ h4 hirr
  have hp₁ := hp.congr_left Z₁ hZ₁
  rcases polar_classification s₂ hind₂ hx₂ hy₂ with hsq | hcf | ⟨h4₂, hirr₂⟩
  · exact hsq₂ hsq
  · rcases h₁ with h₁ | h₁
    · exact smooth_cf_pair_false hp₁ h₁ hx₂ hcf
    · exact cone_cf_pair_false hp₁ h₁ hx₂ hcf
  · obtain ⟨Z₂, hZ₂, h₂⟩ := exists_smooth_or_cone hind₂ hx₂ hy₂ h4₂ hirr₂
    have hp₂ := hp₁.congr_right Z₂ hZ₂
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
    · exact hss _ _ hp₂ h₁ h₂
    · exact smooth_cone_pair_false hp₂ h₁ h₂
    · exact smooth_cone_pair_false hp₂.symm h₂ h₁
    · exact cone_cone_pair_false hp₂ h₁ h₂

end RegularSide

end OctonionRank
