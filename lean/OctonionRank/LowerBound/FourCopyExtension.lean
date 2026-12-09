import OctonionRank.LowerBound.SpinXiErasedLabels

namespace OctonionRank

open Module
open scoped BigOperators

variable {F : Type*} [Field F]

abbrev SpinEnd (F : Type*) [Field F] := (Vec 4 F × Vec 4 F) →ₗ[F] (Vec 4 F × Vec 4 F)

def spinCopyAxis (e : Vec 4 F ≃ₗ[F] Vec 4 F) (i : Fin 4) : Vec 4 F := e (Pi.single i 1)

def spinCopyPlane (e : Vec 4 F ≃ₗ[F] Vec 4 F) (i : Fin 4) : Submodule F (Vec 4 F × Vec 4 F) :=
  (Submodule.span F {spinCopyAxis e i}).prod (Submodule.span F {spinCopyAxis e i})

def spinCopyLocal (e : Vec 4 F ≃ₗ[F] Vec 4 F) : Submodule F (SpinEnd F) where
  carrier := {D | ∀ i, D (spinCopyAxis e i,0) ∈ spinCopyPlane e i ∧
    D (0,spinCopyAxis e i) ∈ spinCopyPlane e i}
  zero_mem' := fun _ => ⟨Submodule.zero_mem _,Submodule.zero_mem _⟩
  add_mem' := fun h k i => ⟨Submodule.add_mem _ (h i).1 (k i).1,Submodule.add_mem _ (h i).2 (k i).2⟩
  smul_mem' s := fun h i => ⟨Submodule.smul_mem _ s (h i).1,Submodule.smul_mem _ s (h i).2⟩

theorem spin_copy_axis_off_coordinate
    (e : Vec 4 F ≃ₗ[F] Vec 4 F) (i j : Fin 4) (hij : j ≠ i)
    (w : Vec 4 F) (hw : w ∈ Submodule.span F {spinCopyAxis e i}) : e.symm w j = 0 := by
  obtain ⟨s,rfl⟩ := Submodule.mem_span_singleton.mp hw
  rw [map_smul,Pi.smul_apply,spinCopyAxis,e.symm_apply_apply]
  simp [hij]

theorem spin_basis_scaling_of_off_coordinates_zero
    (e : Vec 4 F ≃ₗ[F] Vec 4 F) (A : Vec 4 F →ₗ[F] Vec 4 F)
    (h : ∀ i j : Fin 4, j ≠ i → e.symm (A (spinCopyAxis e i)) j = 0) :
    ∃ δ : Vec 4 F, A = spinBasisScaling e δ := by
  classical
  let δ (i : Fin 4) := e.symm (A (spinCopyAxis e i)) i
  refine ⟨δ,((Pi.basisFun F (Fin 4)).map e).ext ?_⟩
  intro i
  rw [Basis.map_apply,Pi.basisFun_apply]
  change A (spinCopyAxis e i) = spinBasisScaling e δ (spinCopyAxis e i)
  apply e.symm.injective
  funext j
  rw [spin_basis_scaling_coordinate]
  by_cases hji : j = i
  · subst j
    have he : e.symm (spinCopyAxis e i) i = 1 := by simp [spinCopyAxis]
    rw [he,mul_one]
  · rw [h i j hji]
    have he : e.symm (spinCopyAxis e i) j = 0 :=
      spin_copy_axis_off_coordinate e i j hji _ (Submodule.subset_span (by simp))
    rw [he,mul_zero]

def spinLowerLeftLinear : SpinEnd F →ₗ[F] (Vec 4 F →ₗ[F] Vec 4 F) where
  toFun := spinLowerLeft
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem standard_spin_lower_left [CharP F 2] (x : Vec 8 F) :
    spinLowerLeft (standardSpinSlice x) = standardSpinCopyOperator x := by
  apply LinearMap.ext
  intro u
  change (standardSpinSlice x (u,0)).2 = _
  rw [standard_spin_slice_blocks]
  simp

theorem spin_dyad_lower_left_diagonal_of_primitive_slice_and_copy_local [CharP F 2]
    (e : Vec 4 F ≃ₗ[F] Vec 4 F)
    (b : Dual F (Vec 4 F × Vec 4 F)) (c : Vec 4 F × Vec 4 F)
    (s : SpinEnd F) (hs : s ∈ spinCopyLocal e) (x : Vec 8 F)
    (hTau : x 1 + x 4 = 0) (hD : spinDyad b c = standardSpinSlice x + s) :
    ∃ δ : Vec 4 F, spinLowerLeft (spinDyad b c) = spinBasisScaling e δ := by
  apply spin_basis_scaling_of_off_coordinates_zero
  intro i j hji
  let u := spinCopyAxis e i
  let coord (w : Vec 4 F) := e.symm w j
  let A := standardSpinCopyOperator x
  have hZ := spin_copy_axis_off_coordinate e i j hji
  have h1 : e.symm (x 0 • u) j = 0 := hZ _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [u])))
  have h7 : e.symm (x 7 • u) j = 0 := hZ _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [u])))
  have h0a : coord ((spinDyad b c (u,0)).1) = 0 := by
    rw [hD,LinearMap.add_apply,Prod.fst_add,standard_spin_slice_blocks]
    change e.symm (x 0 • u + A 0 + (x 1 + x 4) • (0 : Vec 4 F) + (s (u,0)).1) j = 0
    rw [map_zero,smul_zero,add_zero,add_zero,map_add,Pi.add_apply,h1,hZ _ (hs i).1.1,zero_add]
  have h0d : coord ((spinDyad b c (0,u)).2) = 0 := by
    rw [hD,LinearMap.add_apply,Prod.snd_add,standard_spin_slice_blocks]
    change e.symm (A 0 + x 7 • u + (s (0,u)).2) j = 0
    rw [map_zero,zero_add,map_add,Pi.add_apply,h7,hZ _ (hs i).2.2,zero_add]
  have hAu : coord ((spinDyad b c (u,0)).2) = coord (A u) := by
    rw [hD,LinearMap.add_apply,Prod.snd_add,standard_spin_slice_blocks]
    change e.symm (A u + x 7 • (0 : Vec 4 F) + (s (u,0)).2) j = _
    rw [smul_zero,add_zero,map_add,Pi.add_apply,hZ _ (hs i).1.2,add_zero]
  have hAd : coord ((spinDyad b c (0,u)).1) = coord (A u) := by
    rw [hD,LinearMap.add_apply,Prod.fst_add,standard_spin_slice_blocks]
    change e.symm (x 0 • (0 : Vec 4 F) + A u + (x 1 + x 4) • u + (s (0,u)).1) j = _
    rw [hTau,zero_smul,smul_zero,zero_add,add_zero,map_add,Pi.add_apply,hZ _ (hs i).2.1,add_zero]
  have hDet : coord ((spinDyad b c (u,0)).1) * coord ((spinDyad b c (0,u)).2) =
      coord ((spinDyad b c (u,0)).2) * coord ((spinDyad b c (0,u)).1) := by
    dsimp [coord]
    change e.symm (b (u,0) • c.1) j * e.symm (b (0,u) • c.2) j =
      e.symm (b (u,0) • c.2) j * e.symm (b (0,u) • c.1) j
    simp only [map_smul,Pi.smul_apply,smul_eq_mul]
    ring
  rw [h0a,h0d,zero_mul,hAu,hAd] at hDet
  change coord ((spinDyad b c (u,0)).2) = 0
  rw [hAu]
  exact mul_self_eq_zero.mp hDet.symm

theorem four_copy_local_obstructs_full_spin_decomposition [CharP F 2] [IsAlgClosed F]
    (a : Vec 8 F →ₗ[F] Vec 18 F) (E : Finset (Fin 18)) (hE : E.card = 6)
    (hCut : finrank F ((termProjection (F := F) E).comp a).range = 5)
    (b : Fin 18 → Dual F (Vec 4 F × Vec 4 F)) (c : Fin 18 → Vec 4 F × Vec 4 F)
    (hSlices : ∀ x, standardSpinSlice x = ∑ i, a x i • spinDyad (b i) (c i))
    (e : Vec 4 F ≃ₗ[F] Vec 4 F)
    (hLocal : ∀ i ∉ E, spinXi (spinDyad (b i) (c i)) = 0 ∧ spinDyad (b i) (c i) ∈ spinCopyLocal e) :
    False := by
  classical
  let D (i : Fin 18) := spinDyad (b i) (c i)
  let T (i : Fin 18) := spinXi (D i)
  obtain ⟨hId,hRank,hLift⟩ := spin_erased_xi_dimension_and_zero_lifts a E hE hCut b c hSlices
    (fun i hi => (hLocal i hi).1)
  obtain ⟨U,W,hUW,hU,hW,hPlanes⟩ := spin_dyad_nonzero_xi_share_two_planes b c hId hRank
  let Z := copyPlanePreservers U W
  let P := (spinBasisScalingLinear e).range
  have hDiag (i : Fin 18) (hi : T i = 0) :
      ∃ δ : Vec 4 F, spinLowerLeft (D i) = spinBasisScaling e δ := by
    by_cases he : i ∈ E
    · obtain ⟨x,hx⟩ := hLift ⟨i,he⟩ hi
      let s := ∑ k ∈ Finset.univ \ E, a x k • D k
      have hS : s ∈ spinCopyLocal e := by
        apply Submodule.sum_mem
        intro k hk
        exact (spinCopyLocal e).smul_mem _ (hLocal k (Finset.mem_sdiff.mp hk).2).2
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
      have hX : x 1 + x 4 = 0 := by
        have hs := congrArg spinXiLinear hXS
        rw [map_add] at hs
        have hS0 : spinXiLinear s = 0 := by
          change spinXiLinear (∑ k ∈ Finset.univ \ E, a x k • D k) = 0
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
      apply spin_dyad_lower_left_diagonal_of_primitive_slice_and_copy_local e (b i) (c i)
        (-s) ((spinCopyLocal e).neg_mem hS) x hX
      rw [hXS,add_neg_cancel_right]
    · apply spin_basis_scaling_of_off_coordinates_zero
      intro j k hne
      exact spin_copy_axis_off_coordinate e j k hne _ ((hLocal i he).2 j).1.2
  have hD (i : Fin 18) : spinLowerLeft (D i) ∈ P ⊔ Z := by
    by_cases hi : T i = 0
    · obtain ⟨δ,hδ⟩ := hDiag i hi
      exact (show P ≤ P ⊔ Z from le_sup_left) ⟨δ,hδ.symm⟩
    · exact (show Z ≤ P ⊔ Z from le_sup_right) (hPlanes i hi)
  apply primitive_copy_operators_not_lifted U W hUW hU hW e
  intro x _
  have hSum : (∑ i, a x i • spinLowerLeft (D i)) ∈ P ⊔ Z :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hD i)
  have h := congrArg spinLowerLeftLinear (hSlices x)
  rw [map_sum] at h
  simp only [map_smul] at h
  change spinLowerLeft (standardSpinSlice x) = _ at h
  rw [standard_spin_lower_left] at h
  obtain ⟨p,⟨δ,rfl⟩,z,hz,he⟩ := Submodule.mem_sup.mp (h.symm ▸ hSum)
  exact ⟨δ,z,hz,he.symm⟩

end OctonionRank
