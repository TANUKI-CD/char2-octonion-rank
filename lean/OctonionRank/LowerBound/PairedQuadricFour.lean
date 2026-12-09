import OctonionRank.LowerBound.PairedQuadricPair

/-! Basic consequences of a four-dimensional polar span. Combinations of dyads with zero polar
part are alternating, so every linear function of the dyads that kills the alternating
matrices factors through the polar parts. Combinations lying in the alternating matrices
are mapped by the pairing. -/

namespace OctonionRank

open Module Matrix

variable {F : Type*} [Field F]

namespace RegularSide

variable (s : RegularSide F)

theorem combSig_mem_dyadSpan (c : Fin 10 → F) : s.combSig c ∈ s.dyadSpan := by
  change ∑ t, c t • s.dyad t ∈ s.dyadSpan
  exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)

/-- With a four-dimensional polar span, an element of the dyad span with zero polar part is
alternating. -/
theorem alt_of_polar_zero_four [CharP F 2] (hind : LinearIndependent F s.dyad)
    (h4 : finrank F s.polarSpan = 4) {M : Matrix (Fin 4) (Fin 4) F} (hM : M ∈ s.dyadSpan)
    (hp : polarPart M = 0) : IsAltMatrix M := by
  by_contra hnot
  have hnot' : M ∉ altSubmodule F := hnot
  let K := altSubmodule F ⊔ Submodule.span F {M}
  have hKdim : finrank F K = 7 := by
    rw [Submodule.finrank_sup_span_singleton hnot', finrank_altSubmodule]
  have hK : K ≤ s.dyadSpan := sup_le s.alt_le_dyadSpan
    (Submodule.span_le.mpr (by rintro _ rfl; exact hM))
  have hpK : ∀ N ∈ K, polarPart N = 0 := by
    intro N hN
    have : K ≤ LinearMap.ker (polarPart (F := F)) := sup_le (fun N hN => polarPart_alt hN)
      (Submodule.span_le.mpr (by rintro _ rfl; exact hp))
    exact this hN
  have := s.finrank_polarSpan_le_of_ker hind K hK hpK
  omega

/-- Combinations with alternating sum are coefficient vectors. -/
theorem exists_coef_of_alt (hind : LinearIndependent F s.dyad) (c : Fin 10 → F)
    (hc : IsAltMatrix (s.combSig c)) : ∃ v, ∀ t, dot (s.α t) v = c t := by
  obtain ⟨v, hv⟩ := s.onto _ hc
  refine ⟨v, ?_⟩
  rw [s.A_eq_sum] at hv
  have h := Fintype.linearIndependent_iff.mp hind (fun t => dot (s.α t) v - c t) (by
    simp only [sub_smul, Finset.sum_sub_distrib, hv]
    change s.combSig c - s.combSig c = 0
    rw [sub_self])
  intro t; exact sub_eq_zero.mp (h t)

/-- Factorization through the polar parts for a four-dimensional polar span. -/
theorem factor_of_four [CharP F 2] (hind : LinearIndependent F s.dyad)
    (h4 : finrank F s.polarSpan = 4) {X : Type*} [AddCommGroup X] [Module F X]
    (g : Matrix (Fin 4) (Fin 4) F →ₗ[F] X) (hg : ∀ M, IsAltMatrix M → g M = 0) :
    ∃ g' : Matrix (Fin 4) (Fin 4) F →ₗ[F] X, ∀ t, g (s.dyad t) = g' (polarPart (s.dyad t)) := by
  obtain ⟨h, hh⟩ := exists_factor_of_ker_le (polarPart.comp s.combSig) (g.comp s.combSig)
    (fun c hc => hg _ (s.alt_of_polar_zero_four hind h4 (s.combSig_mem_dyadSpan c) hc))
  refine ⟨h, fun t => ?_⟩
  have := hh (Pi.single t 1)
  simp only [LinearMap.comp_apply, combSig_single] at this
  exact this.symm

/-- The pairing on combinations with alternating sum. -/
theorem combSig_pair (s₁ s₂ : RegularSide F) (hα : ∀ t, s₂.α t = s₁.α t)
    (Ψ : Matrix (Fin 4) (Fin 4) F → Matrix (Fin 4) (Fin 4) F) (hA : ∀ v, s₂.A v = Ψ (s₁.A v))
    (hind₁ : LinearIndependent F s₁.dyad) (c : Fin 10 → F) (hc : IsAltMatrix (s₁.combSig c)) :
    s₂.combSig c = Ψ (s₁.combSig c) := by
  obtain ⟨v, hv⟩ := s₁.exists_coef_of_alt hind₁ c hc
  have e1 : s₁.combSig c = s₁.A v := by
    rw [s₁.A_eq_sum]; simp only [combSig, LinearMap.coe_mk, AddHom.coe_mk, hv]
  have e2 : s₂.combSig c = s₂.A v := by
    rw [s₂.A_eq_sum]; simp only [combSig, LinearMap.coe_mk, AddHom.coe_mk, hα, hv]
  rw [e1, e2, hA]

end RegularSide

end OctonionRank
