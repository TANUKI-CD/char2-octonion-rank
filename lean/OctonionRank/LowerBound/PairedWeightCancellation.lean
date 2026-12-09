import OctonionRank.LowerBound.PairCombinationRank
import OctonionRank.LowerBound.SeparatedProductEvaluations

namespace OctonionRank

open Module
open scoped BigOperators Classical

variable {F V P Y Z : Type*} [Field F] [AddCommGroup V] [Module F V] [Module.Finite F V]
variable [AddCommGroup P] [Module F P]

private theorem matched_labels_have_two_members (J : Finset (Fin 5)) (hJ : J.card ≤ 1) :
    ∃ i j : Fin 5, i ∉ J ∧ j ∉ J ∧ i ≠ j := by
  classical
  have hCard : (Finset.univ \ J).card = 5-J.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ \ J).card)
  exact ⟨i,j,(Finset.mem_sdiff.mp hi).2,(Finset.mem_sdiff.mp hj).2,hij⟩

theorem canonical_pair_ratios_equal_one_after_cancellation [CharP F 2]
    (a b : Fin 5 → V) (r : Fin 5 → F) (E : V →ₗ[F] Module.Dual F P)
    (hEval : ∀ i, E (a i) = E (b i)) (hNZ : ∀ i, E (a i) ≠ 0) :
    let u (i : Fin 5) := r i • a i + b i
    let U := Submodule.span F (Set.range u)
    finrank F U = 2 →
    (∀ i j : Fin 5, i ≠ j → finrank F (Submodule.span F ({u i,u j} : Set V)) = 2) →
    (Finset.univ.filter (fun i => r i ≠ 1)).card ≤ 1 →
    (∀ i, r i = 1) ∧ U ≤ E.ker := by
  classical
  dsimp only
  intro hU hTwoIndependent hBad
  let u (i : Fin 5) := r i • a i + b i
  let U := Submodule.span F (Set.range u)
  let J := Finset.univ.filter (fun i => r i ≠ 1)
  change J.card ≤ 1 at hBad
  obtain ⟨i,j,hi,hj,hij⟩ := matched_labels_have_two_members J hBad
  have hi' : r i = 1 := by simpa [J] using hi
  have hj' : r j = 1 := by simpa [J] using hj
  have hZ (i : Fin 5) (hi : r i = 1) : u i ∈ E.ker := by
    apply LinearMap.mem_ker.mpr
    change E (r i • a i + b i) = 0
    rw [hi,one_smul,map_add,← hEval i,← two_smul F,show (2 : F) = 0 from CharP.cast_eq_zero F 2,zero_smul]
  have hSpan : Submodule.span F ({u i,u j} : Set V) = U := by
    apply Submodule.eq_of_le_of_finrank_le
    · apply Submodule.span_le.mpr
      rintro _ (rfl | he)
      · exact Submodule.subset_span ⟨i,rfl⟩
      · obtain rfl := Set.mem_singleton_iff.mp he
        exact Submodule.subset_span ⟨j,rfl⟩
    · have h := hTwoIndependent i j hij
      change finrank F (Submodule.span F ({u i,u j} : Set V)) = 2 at h
      change finrank F U = 2 at hU
      rw [h,hU]
  have hKer : U ≤ E.ker := by
    rw [← hSpan]
    apply Submodule.span_le.mpr
    rintro _ (rfl | he)
    · exact hZ i hi'
    · obtain rfl := Set.mem_singleton_iff.mp he
      exact hZ j hj'
  refine ⟨fun k => ?_,hKer⟩
  have h := LinearMap.mem_ker.mp (hKer (Submodule.subset_span ⟨k,rfl⟩))
  change E (r k • a k + b k) = 0 at h
  rw [map_add,map_smul,← hEval k] at h
  have hCoeff : (r k+1) • E (a k) = 0 := by
    rw [add_smul,one_smul]
    exact h
  have he : r k + 1 = 0 := (smul_eq_zero.mp hCoeff).resolve_right (hNZ k)
  have hTwo : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have hEq : r k - 1 = 0 := by linear_combination he - hTwo
  exact sub_eq_zero.mp hEq

set_option maxHeartbeats 750000 in
theorem pair_weights_have_a_zero_sum_of_unit_and_weight
    (a b : Fin 5 → V) (r s : Fin 5 → F) (E : V →ₗ[F] Module.Dual F P)
    (hEval : ∀ i, E (a i) = E (b i)) (hNZ : ∀ i, E (a i) ≠ 0)
    (hNonprop : ∀ i j, i ≠ j → ∀ t : F, E (a i) ≠ t • E (a j)) (hr : ∀ i, r i ≠ 0)
    (leading : V) (hLeading : leading ≠ 0) (hLeadingEval : E leading = 0)
    (β : Fin 5 → Y → F) (γ : Fin 5 → Z → F) (q : Y → Z → F) (hQ : ∃ y z, q y z ≠ 0)
    (hDiagonal : ∀ i, ∃ y z, β i y * γ i z ≠ 0 ∧ q y z = 0) :
    let u (i : Fin 5) := r i • a i + b i
    let U := Submodule.span F (Set.range u)
    let v (i : Fin 5) := a i + s i • b i
    finrank F U = 2 →
    (Finset.univ.filter (fun i => s i*r i ≠ 1)).card ≤ 1 →
    (∀ i, v i ∈ U ↔ s i*r i = 1) →
    (∀ y z, (∑ i, (β i y * γ i z) • v i) = q y z • leading) →
    ∃ i, 1+s i = 0 := by
  classical
  dsimp only
  intro hU hBad hMatch hSum
  let u (i : Fin 5) := r i • a i + b i
  let U := Submodule.span F (Set.range u)
  let v (i : Fin 5) := a i + s i • b i
  let J := Finset.univ.filter (fun i => s i*r i ≠ 1)
  change J.card ≤ 1 at hBad
  by_contra! hS
  obtain ⟨i,j,hi,hj,hij⟩ := matched_labels_have_two_members J hBad
  have hEvalU (k : Fin 5) (hk : k ∉ J) : E (u k) = (r k*(1+s k)) • E (a k) := by
    have he : s k*r k = 1 := by simpa [J] using hk
    have hu : u k = r k • v k := by
      change r k • a k + b k = r k • (a k + s k • b k)
      rw [smul_add,smul_smul,mul_comm (r k),he,one_smul]
    rw [hu,map_smul]
    change r k • E (a k + s k • b k) = _
    rw [map_add,map_smul,← hEval k,← smul_smul,add_smul,one_smul]
  let e := E.domRestrict U
  have hTwoRows : LinearIndependent F (![E (u i),E (u j)] : Fin 2 → Module.Dual F P) := by
    have hOrig : LinearIndependent F (![E (a i),E (a j)] : Fin 2 → Module.Dual F P) := by
      rw [linearIndependent_fin2]
      exact ⟨hNZ j,fun t h => (hNonprop i j hij t) h.symm⟩
    let t : Fin 2 → Fˣ := ![Units.mk0 (r i*(1+s i)) (mul_ne_zero (hr i) (hS i)),
      Units.mk0 (r j*(1+s j)) (mul_ne_zero (hr j) (hS j))]
    have hScale := hOrig.units_smul t
    change LinearIndependent F (fun k : Fin 2 => t k • (![E (a i),E (a j)] : Fin 2 → Module.Dual F P) k) at hScale
    have he : (fun k : Fin 2 => t k • (![E (a i),E (a j)] : Fin 2 → Module.Dual F P) k) =
        (![E (u i),E (u j)] : Fin 2 → Module.Dual F P) := by
      funext k
      fin_cases k
      · exact (hEvalU i hi).symm
      · exact (hEvalU j hj).symm
    rwa [he] at hScale
  have hRank : 2 ≤ finrank F e.range := by
    let W := Submodule.span F (Set.range (![E (u i),E (u j)] : Fin 2 → Module.Dual F P))
    have hW : finrank F W = 2 := (finrank_span_eq_card hTwoRows).trans (Fintype.card_fin 2)
    rw [← hW]
    apply Submodule.finrank_mono
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    fin_cases k
    · exact ⟨⟨u i,Submodule.subset_span ⟨i,rfl⟩⟩,rfl⟩
    · exact ⟨⟨u j,Submodule.subset_span ⟨j,rfl⟩⟩,rfl⟩
  have hDim := e.finrank_range_add_finrank_ker
  change finrank F e.range + finrank F e.ker = finrank F U at hDim
  change finrank F U = 2 at hU
  have hKer : e.ker = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  have hOutside : leading ∉ U := by
    intro h
    have he : (⟨leading,h⟩ : U) ∈ e.ker := LinearMap.mem_ker.mpr hLeadingEval
    rw [hKer] at he
    exact hLeading (congrArg Subtype.val ((Submodule.mem_bot F).mp he))
  have hAll (k : Fin 5) : v k ∈ U := by
    by_contra h
    have hk : k ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun he => h ((hMatch k).mpr he)⟩
    have hOther (l : Fin 5) (hl : l ≠ k) : v l ∈ U := by
      by_contra he
      have hlj : l ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun he' => he ((hMatch l).mpr he')⟩
      have hLe := Finset.card_le_card (show ({l,k} : Finset (Fin 5)) ⊆ J from by
        intro a ha
        rcases Finset.mem_insert.mp ha with rfl | he'
        · exact hlj
        · exact (Finset.mem_singleton.mp he').symm ▸ hk)
      have hTwo : ({l,k} : Finset (Fin 5)).card = 2 := by simp [hl]
      rw [hTwo] at hLe
      omega
    obtain ⟨y,z,hyz,hq⟩ := hDiagonal k
    let f (i : Fin 5) := (β i y * γ i z) • v i
    have hRest : (∑ i ∈ Finset.univ.erase k, f i) ∈ U := by
      apply Submodule.sum_mem
      intro i hi
      exact U.smul_mem _ (hOther i (Finset.mem_erase.mp hi).1)
    have hZero : (∑ i, f i) = 0 := by
      change (∑ i, (β i y * γ i z) • v i) = 0
      rw [hSum,hq,zero_smul]
    have hSplit := Finset.sum_erase_add (Finset.univ : Finset (Fin 5)) f (Finset.mem_univ k)
    rw [hZero] at hSplit
    have hf : f k ∈ U := by
      have hSplit' : f k + (∑ i ∈ Finset.univ.erase k, f i) = 0 := by rw [add_comm,hSplit]
      rw [eq_neg_of_add_eq_zero_left hSplit']
      exact U.neg_mem hRest
    apply h
    have he := U.smul_mem ((β k y * γ k z)⁻¹) hf
    change ((β k y * γ k z)⁻¹) • ((β k y * γ k z) • v k) ∈ U at he
    rwa [smul_smul,inv_mul_cancel₀ hyz,one_smul] at he
  obtain ⟨y,z,hq⟩ := hQ
  have hIn : (∑ i, (β i y * γ i z) • v i) ∈ U := Submodule.sum_mem _ (fun i _ => U.smul_mem _ (hAll i))
  rw [hSum] at hIn
  have hIn' := U.smul_mem (q y z)⁻¹ hIn
  apply hOutside
  rwa [smul_smul,inv_mul_cancel₀ hq,one_smul] at hIn'

end OctonionRank
