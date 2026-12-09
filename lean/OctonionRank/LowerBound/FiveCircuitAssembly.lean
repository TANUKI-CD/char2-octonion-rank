import OctonionRank.LowerBound.FiveCircuitFinalMain

/-! Assembly of the singular-radical case: the polar structure, the vanishing of `λ`, the group bound, and the
final compression exclude a five-label dependence whose annihilator has totally singular
polar radical. -/

namespace OctonionRank

open Module

set_option linter.unusedSectionVars false

variable {F : Type*} [Field F] [CharP F 2] [IsAlgClosed F]

namespace FiveSparse

variable {d : Decomposition (zornTensor : Tensor 8 8 8 F) 18} {E : Finset (Fin 18)}
  {u v : Vec 8 F} {e₁ e₂ : Fin 18} {y z : Vec 8 F}

/-- The singular-radical data of a five-circuit annihilator lead to a contradiction. -/
theorem impossible [DecidableEq F] (h12 : ZornSingularThreeUsesTwelve F)
    (sp : FiveSparse d E u v e₁ e₂ y z) : False := by
  classical
  obtain ⟨i, hi, x, hxR, hx, hix, hcard⟩ := sp.exists_small_group h12
  obtain ⟨j, hj, k, hk, hji, hki, hjk, hτ, hμ⟩ := sp.exists_jk hxR h12 hx i hi hix
  have hG : ∀ s ∈ sp.core, ∀ s' ∈ sp.core, s ≠ i → s' ≠ i → dot (d.a s) x = 0 →
      dot (d.a s') x = 0 → s = s' := by
    intro s hs s' hs' hsi hs'i hsx hs'x
    by_contra hne
    have hsub : ({i, s, s'} : Finset (Fin 18)) ⊆ sp.core.filter (fun t => dot (d.a t) x = 0) := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hi, hix⟩
      · exact Finset.mem_filter.mpr ⟨hs, hsx⟩
      · exact Finset.mem_filter.mpr ⟨hs', hs'x⟩
    have h3 : ({i, s, s'} : Finset (Fin 18)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hne]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨Ne.symm hsi, Ne.symm hs'i⟩
    have := Finset.card_le_card hsub
    omega
  exact FiveFinal.impossible h12 ⟨hxR, hx, hi, hix, hj, hk, hji, hki, hjk, hτ, hμ, hG,
    sp.lam_vanishes⟩

end FiveSparse

/-- **Five-label dependences with totally singular radical are impossible.** -/
theorem five_frame_singular_radical_impossible [DecidableEq F]
    (h12 : ZornSingularThreeUsesTwelve F)
    {d : Decomposition (zornTensor : Tensor 8 8 8 F) 18} {E : Finset (Fin 18)} {u v : Vec 8 F}
    (fr : FiveFrame d E u v)
    (hSing : ∀ r ∈ pairOrthogonal (labelKernel d.a E) u v, zornNorm r = 0) : False := by
  obtain ⟨e₁, e₂, y, z, sp⟩ := five_sparse_exists h12 fr hSing
  exact sp.impossible h12

end OctonionRank
