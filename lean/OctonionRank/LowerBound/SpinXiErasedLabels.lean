import OctonionRank.LowerBound.SpinXiSpan
import OctonionRank.LowerBound.SmoothConicGale

namespace OctonionRank

open Module
open scoped BigOperators

variable {F : Type*} [Field F]

theorem codimension_one_image_of_submodule_in_line
    {X Y : Type*} [AddCommGroup X] [Module F X] [Module.Finite F X]
    [AddCommGroup Y] [Module F Y] [Module.Finite F Y]
    (Q : X →ₗ[F] Y) (H : Submodule F X) (S : Submodule F Y)
    (hDim : finrank F H + 1 = finrank F X) (hS : finrank F S = 1)
    (hIn : H ≤ S.comap Q) (hOut : ∃ x, Q x ∉ S) :
    finrank F Q.range ≤ 2 ∧ S.comap Q = H := by
  obtain ⟨a,ha⟩ := hOut
  have haH : a ∉ H := fun h => ha (hIn h)
  have hTop : H ⊔ Submodule.span F {a} = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Submodule.finrank_sup_span_singleton haH,hDim]
  have hMap : Q.range ≤ S ⊔ Submodule.span F {Q a} := by
    rw [← Submodule.map_top,← hTop,Submodule.map_sup,Submodule.map_span,Set.image_singleton]
    exact sup_le_sup (Submodule.map_le_iff_le_comap.mpr hIn) le_rfl
  have hSum : finrank F ↥(S ⊔ Submodule.span F {Q a}) = 2 := by
    rw [Submodule.finrank_sup_span_singleton ha,hS]
  refine ⟨(Submodule.finrank_mono hMap).trans_eq hSum,?_⟩
  apply (Submodule.eq_of_le_of_finrank_le hIn ?_).symm
  have hProper : S.comap Q ≠ ⊤ := fun h => ha (show a ∈ S.comap Q from h ▸ Submodule.mem_top)
  have hLt : finrank F (S.comap Q) < finrank F X :=
    (Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hProper)).trans_eq (finrank_top F X)
  omega

theorem spin_erased_xi_dimension_and_zero_lifts [CharP F 2]
    (a : Vec 8 F →ₗ[F] Vec 18 F) (E : Finset (Fin 18)) (hE : E.card = 6)
    (hCut : finrank F ((termProjection (F := F) E).comp a).range = 5)
    (b : Fin 18 → Dual F (Vec 4 F × Vec 4 F)) (c : Fin 18 → Vec 4 F × Vec 4 F)
    (hSlices : ∀ x, standardSpinSlice x = ∑ i, a x i • spinDyad (b i) (c i))
    (hLocal : ∀ i ∉ E, spinXi (spinDyad (b i) (c i)) = 0) :
    let T := fun i => spinXi (spinDyad (b i) (c i))
    LinearMap.id ∈ Submodule.span F (Set.range T) ∧
      finrank F (Submodule.span F (Set.range T)) ≤ 2 ∧
      ∀ i : E, T i.1 = 0 → ∃ x, (termProjection (F := F) E) (a x) = Pi.single i 1 := by
  classical
  dsimp only
  let T (i : Fin 18) := spinXi (spinDyad (b i) (c i))
  let V := Submodule.span F (Set.range T)
  let I : Vec 4 F →ₗ[F] Vec 4 F := LinearMap.id
  let S := Submodule.span F {I}
  let P := (termProjection (F := F) E).comp a
  let Q := (Pi.basisFun F E).constr F (fun i : E => T i.1)
  have hQ (x : E → F) : Q x = ∑ i : E, x i • T i.1 := by simp [Q]
  have hQI (i : E) : Q (Pi.single i 1) = T i.1 := by
    rw [← Pi.basisFun_apply F E i]
    exact (Pi.basisFun F E).constr_basis F _ i
  have hQP (x : Vec 8 F) : Q (P x) = (x 1 + x 4) • I := by
    have h := congrArg (spinXiLinear (F := F)) (hSlices x)
    rw [map_sum] at h
    simp only [map_smul] at h
    rw [hQ]
    change (∑ i : E, a x i.1 • T i.1) = _
    rw [Finset.sum_coe_sort E (fun i => a x i • T i)]
    have hSpin : spinXiLinear (standardSpinSlice x) = (x 1 + x 4) • I := standard_spin_xi_scalar x
    rw [hSpin] at h
    rw [h]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    exact (smul_eq_zero.mpr (Or.inr (hLocal i hi)))
  have hRange : Q.range = V := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      rw [hQ]
      exact V.sum_mem fun i _ => V.smul_mem _ (Submodule.subset_span ⟨i.1,rfl⟩)
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      by_cases hi : i ∈ E
      · exact ⟨Pi.single (⟨i,hi⟩ : E) 1,hQI ⟨i,hi⟩⟩
      · change spinXi (spinDyad (b i) (c i)) ∈ Q.range
        rw [hLocal i hi]
        exact Q.range.zero_mem
  have hId : I ∈ Q.range := by
    refine ⟨P (Pi.single 1 1),?_⟩
    rw [hQP]
    simp
  have hIRank : finrank F I.range = 4 := by
    change finrank F (LinearMap.id : Vec 4 F →ₗ[F] Vec 4 F).range = 4
    rw [LinearMap.range_id,finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  have hI0 : I ≠ 0 := by
    intro h
    rw [h,LinearMap.range_zero,finrank_bot] at hIRank
    omega
  have hOut : ∃ x, Q x ∉ S := by
    by_contra! hn
    have hZero (i : Fin 18) : T i = 0 := by
      by_cases hi : i ∈ E
      · have h : T i ∈ S := hQI ⟨i,hi⟩ ▸ hn (Pi.single (⟨i,hi⟩ : E) 1)
        obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp h
        by_contra hne
        have hs0 : s ≠ 0 := fun he => hne (by rw [← hs,he,zero_smul])
        have hDim := spin_dyad_xi_rank_le_two (b i) (c i)
        change finrank F (T i).range ≤ 2 at hDim
        rw [← hs,LinearMap.range_smul _ _ hs0,hIRank] at hDim
        omega
      · exact hLocal i hi
    have hV : V ≤ ⊥ := Submodule.span_le.mpr (by
      rintro _ ⟨i,rfl⟩
      exact (Submodule.mem_bot F).mpr (hZero i))
    exact hI0 ((Submodule.mem_bot F).mp (hV (hRange ▸ hId)))
  have hDim : finrank F P.range + 1 = finrank F (E → F) := by
    rw [hCut,Module.finrank_fintype_fun_eq_card,Fintype.card_coe,hE]
  have hIn : P.range ≤ S.comap Q := by
    rintro _ ⟨x,rfl⟩
    change Q (P x) ∈ S
    rw [hQP]
    exact S.smul_mem _ (Submodule.subset_span (by simp))
  obtain ⟨hBound,hPreimage⟩ := codimension_one_image_of_submodule_in_line Q P.range S
    hDim (finrank_span_singleton hI0) hIn hOut
  change I ∈ V ∧ finrank F V ≤ 2 ∧ _
  refine ⟨hRange ▸ hId,hRange ▸ hBound,fun i hi => ?_⟩
  change T i.1 = 0 at hi
  have h : Pi.single i 1 ∈ S.comap Q := by
    change Q (Pi.single i 1) ∈ S
    rw [hQI,hi]
    exact S.zero_mem
  change Pi.single i 1 ∈ P.range
  exact hPreimage ▸ h

end OctonionRank
