import OctonionRank.LowerBound.PairedColumnFrames
import OctonionRank.LowerBound.PairContractionRank
import OctonionRank.LowerBound.PairedWeightCancellation

namespace OctonionRank

open Module
open scoped Classical

variable {F V : Type*} [Field F] [CharP F 2] [AddCommGroup V] [Module F V] [Module.Finite F V]
variable {P Y Z : Type u} [AddCommGroup P] [Module F P] [AddCommGroup Y] [Module F Y]
variable [AddCommGroup Z] [Module F Z]

omit [CharP F 2] in
theorem three_factor_relation_all_zero_or_all_nonzero
    (a : Fin 5 → P →ₗ[F] F) (b : Fin 5 → Y →ₗ[F] F) (c : Fin 5 → Z →ₗ[F] F)
    (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0) (hc : ∀ i, c i ≠ 0)
    (haSep : ∀ i j, i ≠ j → ∀ t : F, a i ≠ t • a j)
    (hbSep : ∀ i j, i ≠ j → ∀ t : F, b i ≠ t • b j)
    (hcSep : ∀ i j, i ≠ j → ∀ t : F, c i ≠ t • c j)
    (s : Fin 5 → F) (h : ∀ p y z, (∑ i, s i * (a i p * b i y * c i z)) = 0) :
    (∀ i, s i = 0) ∨ (∀ i, s i ≠ 0) := by
  let X : Fin 3 → Type u := Fin.cases P (Fin.cases Y (fun _ => Z))
  let f (i : Fin 5) (k : Fin 3) : X k → F :=
    Fin.cases (motive := fun k => X k → F) (a i)
      (Fin.cases (motive := fun k => X k.succ → F) (b i) (fun _ => c i)) k
  apply coefficients_of_product_relation_all_zero_or_all_nonzero f s (by decide)
  · intro i k
    fin_cases k
    · exact nonzero_linear_form_has_nonzero_evaluation (a i) (ha i)
    · exact nonzero_linear_form_has_nonzero_evaluation (b i) (hb i)
    · exact nonzero_linear_form_has_nonzero_evaluation (c i) (hc i)
  · intro i j hij k
    fin_cases k
    · exact nonproportional_linear_forms_have_separating_evaluation (a i) (a j) (ha j) (haSep i j hij.symm)
    · exact nonproportional_linear_forms_have_separating_evaluation (b i) (b j) (hb j) (hbSep i j hij.symm)
    · exact nonproportional_linear_forms_have_separating_evaluation (c i) (c j) (hc j) (hcSep i j hij.symm)
  · intro x
    simp only [Fin.prod_univ_three]
    exact h (x 0) (x 1) (x 2)

theorem paired_mode_weights_equal_one
    (v : Fin 5 × Fin 2 → V) (E : V →ₗ[F] Dual F P)
    (b : Fin 5 → Y →ₗ[F] F) (c : Fin 5 → Z →ₗ[F] F)
    (hEval : ∀ i, E (v (i,0)) = E (v (i,1)))
    (hA0 : ∀ i, E (v (i,0)) ≠ 0) (hB0 : ∀ i, b i ≠ 0) (hC0 : ∀ i, c i ≠ 0)
    (hASep : ∀ i j, i ≠ j → ∀ t : F, E (v (i,0)) ≠ t • E (v (j,0)))
    (hBSep : ∀ i j, i ≠ j → ∀ t : F, b i ≠ t • b j)
    (hCSep : ∀ i j, i ≠ j → ∀ t : F, c i ≠ t • c j)
    (hFull : finrank F (Submodule.span F (Set.range v)) = 7)
    (hErase : ∀ i, finrank F (labelSpan (F := F) v (Finset.univ.erase i)) = 7)
    (hPair : ∀ i : Fin 5, finrank F (labelSpan (F := F) v (Finset.univ \ {(i,0),(i,1)})) = 6)
    (hSmall : ∀ S : Finset (Fin 5 × Fin 2), S.card ≤ 4 → LinearIndependent F (fun i : S => v i.1))
    (s : Fin 5 → F) (leading : V) (hLeading : leading ≠ 0) (hLeadingEval : E leading = 0)
    (q : Y → Z → F) (hQ : ∃ y z, q y z ≠ 0)
    (hDiagonal : ∀ i, ∃ y z, b i y * c i z ≠ 0 ∧ q y z = 0)
    (hContraction : ∀ y z, (∑ i, (b i y * c i z) • (v (i,0) + s i • v (i,1))) = q y z • leading) :
    ∀ i, s i = 1 := by
  let a (i : Fin 5) := E (v (i,0))
  have hRel (p : P) (y : Y) (z : Z) :
      (∑ i, (1 + s i) * (a i p * b i y * c i z)) = 0 := by
    have h := congrArg (fun w => E w p) (hContraction y z)
    simp only [map_sum,map_add,map_smul,LinearMap.sum_apply,LinearMap.add_apply,LinearMap.smul_apply,
      smul_eq_mul,hLeadingEval,LinearMap.zero_apply,mul_zero] at h
    rw [← h]
    apply Finset.sum_congr rfl
    intro i _
    rw [← hEval i]
    change (1 + s i) * (a i p * b i y * c i z) = b i y * c i z * (a i p + s i * a i p)
    ring
  have hCases := three_factor_relation_all_zero_or_all_nonzero a b c hA0 hB0 hC0 hASep hBSep hCSep
    (fun i => 1+s i) hRel
  let W := Submodule.span F {leading}
  have hRank : finrank F (Submodule.span F (Set.range (fun i => v (i,0) + s i • v (i,1)))) ≤ 3 := by
    apply paired_combinations_rank_le_three_of_contraction _ b c hBSep hCSep hB0 hC0 W
    · rw [finrank_span_singleton hLeading]
    · intro y z
      rw [hContraction]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton leading))
  obtain ⟨r,hr,hCanon⟩ := five_pair_frames_have_rank_two_canonical_combinations v hFull hErase hPair
  obtain ⟨hBad,hMatch⟩ := weighted_pair_frame_has_at_most_one_mismatch v r s hFull hSmall hCanon hRank
  obtain ⟨i,hi⟩ := pair_weights_have_a_zero_sum_of_unit_and_weight
    (fun i => v (i,0)) (fun i => v (i,1)) r s E hEval hA0 hASep hr leading hLeading hLeadingEval
    (fun i y => b i y) (fun i z => c i z) q hQ hDiagonal hCanon hBad hMatch hContraction
  have h := hCases.resolve_right (fun hall => hall i hi)
  intro i
  have hTwo : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have he := h i
  have hEq : s i - 1 = 0 := by linear_combination he - hTwo
  exact sub_eq_zero.mp hEq

theorem paired_mode_pair_sums_have_rank_two
    (v : Fin 5 × Fin 2 → V) (E : V →ₗ[F] Dual F P)
    (hEval : ∀ i, E (v (i,0)) = E (v (i,1))) (hEval0 : ∀ i, E (v (i,0)) ≠ 0)
    (hFull : finrank F (Submodule.span F (Set.range v)) = 7)
    (hErase : ∀ i, finrank F (labelSpan (F := F) v (Finset.univ.erase i)) = 7)
    (hPair : ∀ i : Fin 5, finrank F (labelSpan (F := F) v (Finset.univ \ {(i,0),(i,1)})) = 6)
    (hSmall : ∀ S : Finset (Fin 5 × Fin 2), S.card ≤ 4 → LinearIndependent F (fun i : S => v i.1))
    (hRank : finrank F (Submodule.span F (Set.range (fun i : Fin 5 => v (i,0) + v (i,1)))) ≤ 3) :
    let U := Submodule.span F (Set.range (fun i : Fin 5 => v (i,0) + v (i,1)))
    finrank F U = 2 ∧ U ≤ E.ker := by
  obtain ⟨r,_,hCanon⟩ := five_pair_frames_have_rank_two_canonical_combinations v hFull hErase hPair
  obtain ⟨hBad,_⟩ := weighted_pair_frame_has_at_most_one_mismatch v r (fun _ => 1) hFull hSmall hCanon
    (by
      have he : (fun i : Fin 5 => v (i,0) + (1 : F) • v (i,1)) = (fun i => v (i,0) + v (i,1)) :=
        funext (fun i => by rw [one_smul])
      rwa [he])
  obtain ⟨_,hLI⟩ := pair_combinations_nonzero_and_two_independent v hSmall r (fun _ => 1)
    (fun _ => Or.inr one_ne_zero)
  simp only [one_mul] at hBad
  obtain ⟨hOne,hKer⟩ := canonical_pair_ratios_equal_one_after_cancellation
    (fun i => v (i,0)) (fun i => v (i,1)) r E hEval hEval0 hCanon (fun i j hij => by
      have he := hLI i j hij
      change finrank F (Submodule.span F
        ({r i • v (i,0) + (1 : F) • v (i,1),r j • v (j,0) + (1 : F) • v (j,1)} : Set V)) = 2 at he
      rw [one_smul,one_smul] at he
      exact he) hBad
  have he : (fun i : Fin 5 => r i • v (i,0) + v (i,1)) = (fun i => v (i,0) + v (i,1)) :=
    funext (fun i => by rw [hOne i,one_smul])
  rw [he] at hCanon hKer
  exact ⟨hCanon,hKer⟩

end OctonionRank
