import OctonionRank.LowerBound.SingularThreeTwelveNarrow
import OctonionRank.Statements.ExclusionStatements

/-! Reduction of the twelve-label bound for totally singular three-spaces to the case in which
the seven labels outside an eleven-label restriction have second and output factors both of rank
at least six. -/

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

/-- The seven labels outside an eleven-label totally singular three-space cannot have second
factors of rank at most five. -/
theorem zorn_eleven_label_second_extras_rank [CharP F 2]
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (W : Submodule F (Vec 8 F))
    (hW : finrank F W = 3) (hWN : TotallySingular W) (h11 : (subspaceSupport d.a W).card = 11)
    (hb : finrank F (labelSpan (F := F) d.b (Finset.univ \ subspaceSupport d.a W)) ≤ 5) : False := by
  obtain ⟨g, hg⟩ := zorn_singular_three_canonical_autotopy W hW hWN
  let d' := d.autotopyTransport g.symm
  have hS : subspaceSupport d'.a (canonicalSingularThreeSpace : Submodule F (Vec 8 F)) =
      subspaceSupport d.a W := by
    ext i
    simp only [mem_subspaceSupport]
    constructor
    · rintro ⟨x, hx, hne⟩
      rw [← hg] at hx
      obtain ⟨w, hw, rfl⟩ := hx
      refine ⟨w, hw, ?_⟩
      rw [autotopyTransport_a] at hne
      change dot (d.a i) (g.first.symm (g.first w)) ≠ 0 at hne
      rwa [LinearEquiv.symm_apply_apply] at hne
    · rintro ⟨w, hw, hne⟩
      refine ⟨g.first w, hg ▸ ⟨w, hw, rfl⟩, ?_⟩
      rw [autotopyTransport_a]
      change dot (d.a i) (g.first.symm (g.first w)) ≠ 0
      rwa [LinearEquiv.symm_apply_apply]
  apply zorn_canonical_eleven_second_extras_rank d'
  · rw [hS]; exact h11
  · rw [hS, autotopyTransport_finrank_b]; exact hb

/-- The seven labels outside an eleven-label totally singular three-space cannot have output
factors of rank at most five. This follows from the second-factor statement after exchanging the
second and output modes. -/
theorem zorn_eleven_label_output_extras_rank [CharP F 2]
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (W : Submodule F (Vec 8 F))
    (hW : finrank F W = 3) (hWN : TotallySingular W) (h11 : (subspaceSupport d.a W).card = 11)
    (hc : finrank F (labelSpan (F := F) d.c (Finset.univ \ subspaceSupport d.a W)) ≤ 5) : False := by
  let D := d.toZornTrilinear.swapSecondThird.toCoordinate
  let W' := W.map (stt_zornConjugateEquiv (F := F)).toLinearMap
  have hDa (i : Fin 18) (x : Vec 8 F) : dot (D.a i) (zornConjugate x) = dot (d.a i) x :=
    stt_dot_polar_conjugate_polar _ _
  have hS : subspaceSupport D.a W' = subspaceSupport d.a W := by
    ext i
    simp only [mem_subspaceSupport]
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, h⟩
      exact ⟨w, hw, by rwa [LinearEquiv.coe_coe, stt_zornConjugateEquiv_apply, hDa] at h⟩
    · rintro ⟨w, hw, h⟩
      exact ⟨_, ⟨w, hw, rfl⟩, by rwa [LinearEquiv.coe_coe, stt_zornConjugateEquiv_apply, hDa]⟩
  have hRank (S : Finset (Fin 18)) :
      finrank F (labelSpan (F := F) D.b S) = finrank F (labelSpan (F := F) d.c S) :=
    finrank_labelSpan_unchanged_of_injective d.c S polarDualCoordinatesLinear
      (Function.LeftInverse.injective polarDualCoordinates_involutive)
  apply zorn_eleven_label_second_extras_rank D W' ((LinearEquiv.finrank_map_eq _ _).trans hW)
    (stt_totallySingular_map_conjugate W hWN)
  · rw [hS]; exact h11
  · rw [hS, hRank]; exact hc

/-- The remaining case: an eleven-label totally singular three-space whose seven other labels
have second and output factors both of rank at least six. -/
def ZornNoElevenLabelWideExtras (F : Type*) [Field F] : Prop :=
  ∀ (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (W : Submodule F (Vec 8 F)),
    finrank F W = 3 → TotallySingular W → (subspaceSupport d.a W).card = 11 →
    6 ≤ finrank F (labelSpan (F := F) d.b (Finset.univ \ subspaceSupport d.a W)) →
    6 ≤ finrank F (labelSpan (F := F) d.c (Finset.univ \ subspaceSupport d.a W)) → False

/-- The twelve-label bound follows once the wide case is excluded. -/
theorem zorn_singular_three_uses_twelve_of_no_wide_extras [CharP F 2]
    (hWide : ZornNoElevenLabelWideExtras F) : ZornSingularThreeUsesTwelve F := by
  intro d W hW hWN
  have h11 := zorn_singular_three_subspace_support_lower d W hW hWN
  by_contra hlt
  have hEq : (subspaceSupport d.a W).card = 11 := by omega
  by_cases hb : finrank F (labelSpan (F := F) d.b (Finset.univ \ subspaceSupport d.a W)) ≤ 5
  · exact zorn_eleven_label_second_extras_rank d W hW hWN hEq hb
  by_cases hc : finrank F (labelSpan (F := F) d.c (Finset.univ \ subspaceSupport d.a W)) ≤ 5
  · exact zorn_eleven_label_output_extras_rank d W hW hWN hEq hc
  exact hWide d W hW hWN hEq (by omega) (by omega)

end OctonionRank
