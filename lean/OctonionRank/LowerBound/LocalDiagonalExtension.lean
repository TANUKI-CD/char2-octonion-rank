import OctonionRank.LowerBound.FourCopyExtension
import OctonionRank.LowerBound.CopyRankOnePerturbation

namespace OctonionRank

open Module
open scoped BigOperators

variable {F : Type*} [Field F] [CharP F 2] [IsAlgClosed F]

theorem locally_diagonal_lower_left_obstructs_full_spin_decomposition
    (a : Vec 8 F →ₗ[F] Vec 18 F) (E : Finset (Fin 18)) (hE : E.card = 6)
    (hCut : finrank F ((termProjection (F := F) E).comp a).range = 5)
    (b : Fin 18 → Dual F (Vec 4 F × Vec 4 F)) (c : Fin 18 → Vec 4 F × Vec 4 F)
    (hSlices : ∀ x, standardSpinSlice x = ∑ i, a x i • spinDyad (b i) (c i))
    (e : Vec 4 F ≃ₗ[F] Vec 4 F)
    (hLocal : ∀ i ∉ E, spinXi (spinDyad (b i) (c i)) = 0 ∧
      spinLowerLeft (spinDyad (b i) (c i)) ∈ (spinBasisScalingLinear e).range) :
    False := by
  classical
  let D (i : Fin 18) := spinDyad (b i) (c i)
  let T (i : Fin 18) := spinXi (D i)
  let R (i : Fin 18) := spinLowerLeft (D i)
  let P := (spinBasisScalingLinear e).range
  obtain ⟨hId,hRank,hLift⟩ := spin_erased_xi_dimension_and_zero_lifts a E hE hCut b c hSlices
    (fun i hi => (hLocal i hi).1)
  obtain ⟨U,W,hUW,hU,hW,hPlanes⟩ := spin_dyad_nonzero_xi_share_two_planes b c hId hRank
  let Z := copyPlanePreservers U W
  have hZeroXi (i : Fin 18) (hi : T i = 0) : R i ∈ P := by
    by_cases he : i ∈ E
    · obtain ⟨x,hx⟩ := hLift ⟨i,he⟩ hi
      let J := Finset.univ \ E
      let s := ∑ k ∈ J, a x k • D k
      have hXS : standardSpinSlice x = D i + s := by
        have hOne (k : Fin 18) (hk : k ∈ E) :
            a x k = (Pi.single (⟨i,he⟩ : E) (1 : F) : E → F) ⟨k,hk⟩ := congrFun hx ⟨k,hk⟩
        have hPart : ∑ k ∈ E, a x k • D k = D i := by
          rw [Finset.sum_eq_single_of_mem i he]
          · rw [hOne i he]
            simp
          · intro k hk hne
            rw [hOne k hk,Pi.single_eq_of_ne (fun h => hne (congrArg Subtype.val h)),zero_smul]
        rw [hSlices x,← Finset.sum_sdiff (Finset.subset_univ E) (f := fun k => a x k • D k),hPart,add_comm]
      have hTau : x 1 + x 4 = 0 := by
        have hs := congrArg spinXiLinear hXS
        rw [map_add] at hs
        have hS0 : spinXiLinear s = 0 := by
          change spinXiLinear (∑ k ∈ J, a x k • D k) = 0
          rw [map_sum]
          apply Finset.sum_eq_zero
          intro k hk
          rw [map_smul]
          change a x k • spinXi (spinDyad (b k) (c k)) = 0
          rw [(hLocal k (Finset.mem_sdiff.mp hk).2).1,smul_zero]
        have hDi : spinXiLinear (D i) = 0 := hi
        rw [hS0,hDi,zero_add] at hs
        change spinXi (standardSpinSlice x) = 0 at hs
        rw [standard_spin_xi_scalar,smul_eq_zero] at hs
        exact hs.resolve_right (by
          intro h
          have he := congrFun (LinearMap.congr_fun h (Pi.single 0 1)) 0
          simp at he)
      have hLow : standardSpinCopyOperator x = R i + spinLowerLeft s := by
        have h := congrArg spinLowerLeftLinear hXS
        rw [map_add] at h
        change spinLowerLeft (standardSpinSlice x) = _ at h
        rwa [standard_spin_lower_left] at h
      have hLocalS : spinLowerLeft s ∈ P := by
        change spinLowerLeftLinear (∑ k ∈ J, a x k • D k) ∈ P
        rw [map_sum]
        apply Submodule.sum_mem
        intro k hk
        rw [map_smul]
        exact P.smul_mem _ (hLocal k (Finset.mem_sdiff.mp hk).2).2
      have hLocalS' := hLocalS
      obtain ⟨δ,hδ⟩ := hLocalS'
      let φ := (b i).comp (LinearMap.inl F (Vec 4 F) (Vec 4 F))
      have hNeg : φ.smulRight (-(c i).2) = -(R i) := by
        apply LinearMap.ext
        intro v
        change b i (v,0) • (-(c i).2) = -(b i (v,0) • (c i).2)
        rw [smul_neg]
      have hLiftA : standardSpinCopyOperator x + φ.smulRight (-(c i).2) = spinBasisScaling e δ := by
        change standardSpinCopyOperator x + _ = spinBasisScalingLinear e δ
        rw [hNeg,hδ,hLow]
        abel
      obtain ⟨t,ht⟩ := primitive_spin_operator_scalar_of_rank_one_diagonal_lift x hTau φ
        (-(c i).2) e δ hLiftA
      have hIdentity : LinearMap.id ∈ P := ⟨fun _ => 1,spin_basis_scaling_identity e⟩
      have hA : standardSpinCopyOperator x ∈ P := by
        rw [ht]
        exact P.smul_mem t hIdentity
      have hR : standardSpinCopyOperator x - spinLowerLeft s = R i := by
        rw [hLow,add_sub_cancel_right]
      rw [← hR]
      exact P.sub_mem hA hLocalS
    · exact (hLocal i he).2
  have hD (i : Fin 18) : R i ∈ P ⊔ Z := by
    by_cases hi : T i = 0
    · exact (show P ≤ P ⊔ Z from le_sup_left) (hZeroXi i hi)
    · exact (show Z ≤ P ⊔ Z from le_sup_right) (hPlanes i hi)
  apply primitive_copy_operators_not_lifted U W hUW hU hW e
  intro x _
  have hSum : (∑ i, a x i • R i) ∈ P ⊔ Z :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hD i)
  have h := congrArg spinLowerLeftLinear (hSlices x)
  rw [map_sum] at h
  simp only [map_smul] at h
  change spinLowerLeft (standardSpinSlice x) = _ at h
  rw [standard_spin_lower_left] at h
  obtain ⟨p,⟨δ,rfl⟩,z,hz,he⟩ := Submodule.mem_sup.mp (h.symm ▸ hSum)
  exact ⟨δ,z,hz,he.symm⟩

end OctonionRank
