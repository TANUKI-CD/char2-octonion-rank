import OctonionRank.LowerBound.SeparatedProductEvaluations
import OctonionRank.LowerBound.PairCombinationRank

namespace OctonionRank

open Module

variable {F V Y Z : Type*} [Field F] [AddCommGroup V] [Module F V] [Module.Finite F V]
variable [AddCommGroup Y] [Module F Y] [AddCommGroup Z] [Module F Z]

theorem pair_coefficient_vectors_span_at_least_three
    (b : Fin 5 → Y →ₗ[F] F) (c : Fin 5 → Z →ₗ[F] F)
    (hb : ∀ i j, i ≠ j → ∀ t : F, b i ≠ t • b j)
    (hc : ∀ i j, i ≠ j → ∀ t : F, c i ≠ t • c j)
    (hb0 : ∀ i, b i ≠ 0) (hc0 : ∀ i, c i ≠ 0) :
    3 ≤ finrank F (Submodule.span F (Set.range (fun yz : Y × Z => fun i => b i yz.1 * c i yz.2))) := by
  let cast : Fin 3 ↪ Fin 5 := Fin.castLEEmb (by decide)
  let W := Submodule.span F (Set.range (fun yz : Y × Z => fun i => b i yz.1 * c i yz.2))
  let f : (Fin 5 → F) →ₗ[F] (Fin 3 → F) := {
    toFun x i := x (cast i)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  have hStd (i : Fin 3) : (Pi.single i 1 : Fin 3 → F) ∈ W.map f := by
    let j := i + 1
    let k := i + 2
    have hij : i ≠ j := by dsimp [j]; omega
    have hik : i ≠ k := by dsimp [k]; omega
    obtain ⟨y,hy,hyj⟩ := nonproportional_linear_forms_have_separating_evaluation (b (cast i))
      (b (cast j)) (hb0 _) (hb _ _ (fun h => hij (cast.injective h)))
    obtain ⟨z,hz,hzk⟩ := nonproportional_linear_forms_have_separating_evaluation (c (cast i))
      (c (cast k)) (hc0 _) (hc _ _ (fun h => hik (cast.injective h)))
    let w := fun n => b n y * c n z
    let t := (b (cast i) y * c (cast i) z)⁻¹
    have hw : w ∈ W := Submodule.subset_span ⟨(y,z),rfl⟩
    have hEq : f (t • w) = Pi.single i 1 := by
      funext l
      change t * (b (cast l) y * c (cast l) z) = (Pi.single i 1 : Fin 3 → F) l
      have hl : l = i ∨ l = j ∨ l = k := by dsimp [j,k]; omega
      rcases hl with rfl | rfl | rfl
      · rw [Pi.single_eq_same]
        exact inv_mul_cancel₀ (mul_ne_zero hy hz)
      · simp [hij.symm,hyj]
      · simp [hik.symm,hzk]
    exact ⟨t • w,W.smul_mem t hw,hEq⟩
  have hTop : W.map f = ⊤ := by
    have h := (Pi.basisFun F (Fin 3)).span_eq
    rw [eq_top_iff,← h]
    exact Submodule.span_le.mpr (by
      rintro _ ⟨i,rfl⟩
      change (Pi.basisFun F (Fin 3)) i ∈ W.map f
      rw [Pi.basisFun_apply]
      exact hStd i)
  have hDim := Submodule.finrank_map_le f W
  rw [hTop,finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hDim
  exact hDim

theorem paired_combinations_rank_le_three_of_contraction
    (a : Fin 5 → V) (b : Fin 5 → Y →ₗ[F] F) (c : Fin 5 → Z →ₗ[F] F)
    (hb : ∀ i j, i ≠ j → ∀ t : F, b i ≠ t • b j)
    (hc : ∀ i j, i ≠ j → ∀ t : F, c i ≠ t • c j)
    (hb0 : ∀ i, b i ≠ 0) (hc0 : ∀ i, c i ≠ 0)
    (W : Submodule F V) (hW : finrank F W ≤ 1)
    (hEval : ∀ y z, (∑ i, (b i y * c i z) • a i) ∈ W) :
    finrank F (Submodule.span F (Set.range a)) ≤ 3 := by
  let E := Submodule.span F (Set.range (fun yz : Y × Z => fun i => b i yz.1 * c i yz.2))
  let C := Fintype.linearCombination F a
  let L := W.mkQ.comp C
  have hE : E ≤ L.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨y,z⟩,rfl⟩
    apply LinearMap.mem_ker.mpr
    change W.mkQ (C (fun i => b i y * c i z)) = 0
    rw [← LinearMap.mem_ker,Submodule.ker_mkQ]
    simpa [C,Fintype.linearCombination_apply] using hEval y z
  have hK := (pair_coefficient_vectors_span_at_least_three b c hb hc hb0 hc0).trans
    (Submodule.finrank_mono hE)
  have hL := L.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hL
  have hDim := finrank_of_submodule_and_quotient_image W C.range
  rw [← LinearMap.range_comp] at hDim
  change finrank F L.range + finrank F (C.range ⊓ W : Submodule F V) = finrank F C.range at hDim
  have hI := (Submodule.finrank_mono (inf_le_right : C.range ⊓ W ≤ W)).trans hW
  have hR : C.range = Submodule.span F (Set.range a) := Fintype.range_linearCombination F a
  rw [← hR]
  omega

end OctonionRank
