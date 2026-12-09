import OctonionRank.LowerBound.SingularThree
import OctonionRank.LowerBound.SeparatedProductEvaluations

namespace OctonionRank

open Module

variable {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V]

theorem finite_nonzero_forms_avoid_zeros [Infinite F] (a : ι → V →ₗ[F] F)
    (J : Finset ι) (ha : ∀ i ∈ J, a i ≠ 0) :
    ∃ v, ∀ i ∈ J, a i v ≠ 0 := by
  classical
  induction J using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨v,hv⟩ := ih (fun j hj => ha j (Finset.mem_insert_of_mem hj))
    obtain ⟨w,hw⟩ := nonzero_linear_form_has_nonzero_evaluation (a i) (ha i (Finset.mem_insert_self i S))
    have hNonempty (j : (insert i S : Finset ι)) : a j.1 v ≠ 0 ∨ a j.1 w ≠ 0 := by
      rcases Finset.mem_insert.mp j.2 with he | he
      · exact Or.inr (he.symm ▸ hw)
      · exact Or.inl (hv j.1 he)
    obtain ⟨t,ht⟩ := affine_family_avoid_zeros (fun j : (insert i S : Finset ι) => a j.1 v)
      (fun j : (insert i S : Finset ι) => a j.1 w) hNonempty
    refine ⟨v + t • w,fun j hj => ?_⟩
    rw [map_add,map_smul,smul_eq_mul,mul_comm t]
    exact ht ⟨j,hj⟩

theorem span_of_common_nonzero_evaluations [Infinite F] [Fintype ι]
    (a : ι → V →ₗ[F] F) (ha : ∀ i, a i ≠ 0) :
    Submodule.span F {v : V | ∀ i, a i v ≠ 0} = ⊤ := by
  classical
  obtain ⟨v,hv⟩ := finite_nonzero_forms_avoid_zeros a Finset.univ (fun i _ => ha i)
  let U := Submodule.span F {w : V | ∀ i, a i w ≠ 0}
  have hvU : v ∈ U := Submodule.subset_span (fun i => hv i (Finset.mem_univ _))
  apply top_unique
  intro w _
  let A : Option ι → F := fun i => i.elim 0 (fun j => a j v)
  let B : Option ι → F := fun i => i.elim 1 (fun j => a j w)
  have hAB (i : Option ι) : A i ≠ 0 ∨ B i ≠ 0 := by
    cases i
    · exact Or.inr one_ne_zero
    · exact Or.inl (hv _ (Finset.mem_univ _))
  obtain ⟨t,ht⟩ := affine_family_avoid_zeros A B hAB
  have ht0 : t ≠ 0 := by simpa [A,B] using ht none
  have hwU : v + t • w ∈ U := by
    apply Submodule.subset_span
    intro i
    rw [map_add,map_smul,smul_eq_mul,mul_comm t]
    exact ht (some i)
  have h := U.smul_mem t⁻¹ (U.sub_mem hwU hvU)
  rwa [add_sub_cancel_left,smul_smul,inv_mul_cancel₀ ht0,one_smul] at h

def singularThreeExteriorInput : Vec 3 F →ₗ[F] Vec 8 F where
  toFun x := ![0,-x 1,-x 2,0,0,0,0,x 0]
  map_add' x y := by funext i; fin_cases i <;> simp [add_comm]
  map_smul' s x := by funext i; fin_cases i <;> simp [mul_neg]

theorem canonical_singular_three_moving_exterior_in_kernel (x : Vec 3 F) :
    zorn ((canonicalSingularThree : Matrix (Fin 8) (Fin 3) F).mulVec x) (singularThreeExteriorInput x) = 0 := by
  rw [canonicalSingularThree_mulVec]
  funext i
  fin_cases i <;> simp [singularThreeExteriorInput,zorn,mul_comm]

theorem canonical_singular_three_missing_input_in_kernel (x : Vec 3 F) :
    zorn ((canonicalSingularThree : Matrix (Fin 8) (Fin 3) F).mulVec x) (Pi.single 6 1) = 0 := by
  rw [canonicalSingularThree_mulVec]
  funext i
  fin_cases i <;> simp [zorn]

set_option maxHeartbeats 650000 in
theorem canonical_singular_three_generic_right_kernel_span [Infinite F] [Fintype ι]
    (a : ι → Vec 3 F →ₗ[F] F) (ha : ∀ i, a i ≠ 0) :
    7 ≤ finrank F (Submodule.span F {y : Vec 8 F | ∃ x : Vec 3 F,
      (∀ i, a i x ≠ 0) ∧ x ≠ 0 ∧ zorn (canonicalSingularThree.mulVec x) y = 0}) := by
  classical
  let G := {x : Vec 3 F | (∀ i, a i x ≠ 0) ∧ x ≠ 0}
  let W := Submodule.span F {y : Vec 8 F | ∃ x : Vec 3 F,
    (∀ i, a i x ≠ 0) ∧ x ≠ 0 ∧ zorn (canonicalSingularThree.mulVec x) y = 0}
  have hG : Submodule.span F G = ⊤ := by
    apply top_unique
    rw [← span_of_common_nonzero_evaluations a ha]
    apply Submodule.span_le.mpr
    intro x hx
    by_cases h : x = 0
    · rw [h]
      exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨hx,h⟩
  have hNonempty : ∃ x ∈ G, True := by
    by_contra! h
    have hEmpty : G = ∅ := Set.eq_empty_iff_forall_notMem.mpr (fun x hx => h x hx)
    rw [hEmpty,Submodule.span_empty] at hG
    exact bot_ne_top hG
  obtain ⟨x,hx,_⟩ := hNonempty
  have hMissing : (Pi.single 6 1 : Vec 8 F) ∈ W :=
    Submodule.subset_span ⟨x,hx.1,hx.2,canonical_singular_three_missing_input_in_kernel x⟩
  have hExt : singularThreeExteriorInput.range ≤ W := by
    have he : Submodule.map singularThreeExteriorInput (Submodule.span F G) =
        singularThreeExteriorInput.range := by rw [hG,Submodule.map_top]
    rw [← he,Submodule.map_span]
    exact Submodule.span_le.mpr (by
      rintro _ ⟨v,hv,rfl⟩
      exact Submodule.subset_span ⟨v,hv.1,hv.2,canonical_singular_three_moving_exterior_in_kernel v⟩)
  have hIndependent : ∃ z ∈ G, z ∉ Submodule.span F {x} := by
    by_contra! h
    have he : Submodule.span F G ≤ Submodule.span F {x} := Submodule.span_le.mpr h
    have hDim := Submodule.finrank_mono he
    rw [hG,finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_fin,finrank_span_singleton hx.2] at hDim
    omega
  obtain ⟨z,hz,hzX⟩ := hIndependent
  have hDot (u v : Vec 3 F) (h : dotLinear u = dotLinear v) : u = v := by
    funext i
    have he := LinearMap.congr_fun h (Pi.single i 1)
    change dot u (Pi.single i 1) = dot v (Pi.single i 1) at he
    simpa [dot,Pi.single_apply,mul_ite] using he
  have hSep (s : F) : dotLinear z ≠ s • dotLinear x := by
    intro h
    have he : z = s • x := hDot z (s • x) (h.trans (by
      apply LinearMap.ext
      intro u
      change s * dot x u = dot (s • x) u
      simp [dot,Finset.mul_sum,mul_assoc]))
    exact hzX (Submodule.mem_span_singleton.mpr ⟨s,he.symm⟩)
  have h0 : dotLinear (0 : Vec 3 F) = 0 := by
    apply LinearMap.ext
    intro y
    change dot 0 y = 0
    simp [dot]
  have hX : dotLinear x ≠ 0 := fun he => hx.2 (hDot x 0 (he.trans h0.symm))
  obtain ⟨v,hv,hv0⟩ := nonproportional_linear_forms_have_separating_evaluation (dotLinear z) (dotLinear x) hX hSep
  have hScalar (u : Vec 3 F) : singularThreeScalarInput u ∈ W := by
    let s := dot z u / dot z v
    have hSepV : singularThreeScalarInput v ∈ W := Submodule.subset_span ⟨x,hx.1,hx.2,by
      rw [singularThree_scalar]
      change dot x v = 0 at hv0
      rw [hv0]
      simp⟩
    have hDotZ : dot z (u - s • v) = 0 := by
      change dotLinear z (u - s • v) = 0
      rw [map_sub,map_smul,smul_eq_mul]
      change dot z u - (dot z u / dot z v) * dot z v = 0
      have hv' : dot z v ≠ 0 := hv
      rw [div_mul_cancel₀ _ hv',sub_self]
    have hOther : singularThreeScalarInput (u - s • v) ∈ W := Submodule.subset_span ⟨z,hz.1,hz.2,by
      rw [singularThree_scalar,hDotZ]
      simp⟩
    have h := W.add_mem hOther (W.smul_mem s hSepV)
    rwa [← map_smul,← map_add,sub_add_cancel] at h
  let pr : Vec 8 F →ₗ[F] F := LinearMap.proj (3 : Fin 8)
  have hPr : pr.range = ⊤ := LinearMap.range_eq_top.mpr (fun t => by
    let y : Vec 8 F := Pi.single 3 t
    refine ⟨y,?_⟩
    change y 3 = t
    simp [y])
  have hDim := pr.finrank_range_add_finrank_ker
  rw [hPr,finrank_top,Module.finrank_self,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hDim
  have hIn : pr.ker ≤ W := by
    intro y hy
    have hy3 : y 3 = 0 := hy
    have he : y = singularThreeScalarInput ![y 0,y 4,y 5] +
        singularThreeExteriorInput ![y 7,-y 1,-y 2] + y 6 • Pi.single 6 1 := by
      funext i
      fin_cases i <;> simp [singularThreeScalarInput,singularThreeExteriorInput,hy3]
    rw [he]
    exact W.add_mem (W.add_mem (hScalar _) (hExt (LinearMap.mem_range_self _ _))) (W.smul_mem _ hMissing)
  have hBound := Submodule.finrank_mono hIn
  change 7 ≤ finrank F W
  omega

def singularThreeRightToOutputKernel : Vec 8 F ≃ₗ[F] Vec 8 F where
  toFun y := ![y 3,-y 2,y 1,y 0,y 5,-y 4,y 7,y 6]
  invFun z := ![z 3,z 2,-z 1,z 0,-z 5,z 4,z 7,z 6]
  left_inv y := by funext i; fin_cases i <;> simp
  right_inv z := by funext i; fin_cases i <;> simp
  map_add' x y := by funext i; fin_cases i <;> simp [add_comm]
  map_smul' s x := by funext i; fin_cases i <;> simp [mul_neg]

theorem canonical_singular_three_right_kernel_maps_to_output_kernel
    (x : Vec 3 F) (y : Vec 8 F) (hx : x ≠ 0)
    (hy : zorn ((canonicalSingularThree : Matrix (Fin 8) (Fin 3) F).mulVec x) y = 0) :
    ∀ z : Vec 8 F, dot (zorn ((canonicalSingularThree : Matrix (Fin 8) (Fin 3) F).mulVec x) z)
      (singularThreeRightToOutputKernel y) = 0 := by
  rw [canonicalSingularThree_mulVec] at hy
  have h0 : x 0 * y 0 + x 1 * y 4 + x 2 * y 5 = 0 := by simpa [zorn] using congrFun hy (0 : Fin 8)
  have h1 : x 0 * y 1 + y 7 * x 1 = 0 := by simpa [zorn] using congrFun hy (1 : Fin 8)
  have h2 : x 0 * y 2 + y 7 * x 2 = 0 := by simpa [zorn] using congrFun hy (2 : Fin 8)
  have h6 : x 1 * y 2 - x 2 * y 1 = 0 := by simpa [zorn] using congrFun hy (6 : Fin 8)
  have hy3 : y 3 = 0 := by
    by_contra hyN
    apply hx
    have h3 : x 0 * y 3 = 0 := by simpa [zorn] using congrFun hy (3 : Fin 8)
    have h4 : x 2 * y 3 = 0 := by simpa [zorn] using congrFun hy (4 : Fin 8)
    have h5 : x 1 * y 3 = 0 := by simpa [zorn] using congrFun hy (5 : Fin 8)
    funext i
    fin_cases i
    · exact (mul_eq_zero.mp h3).resolve_right hyN
    · exact (mul_eq_zero.mp h5).resolve_right hyN
    · exact (mul_eq_zero.mp h4).resolve_right hyN
  intro z
  rw [canonicalSingularThree_mulVec]
  simp [dot,singularThreeRightToOutputKernel,zorn,hy3,Fin.sum_univ_succ]
  linear_combination -z 1 * h2 + z 2 * h1 - z 7 * h6 + z 3 * h0

theorem canonical_singular_three_generic_output_kernel_span [Infinite F] [Fintype ι]
    (a : ι → Vec 3 F →ₗ[F] F) (ha : ∀ i, a i ≠ 0) :
    7 ≤ finrank F (Submodule.span F {z : Vec 8 F | ∃ x : Vec 3 F,
      (∀ i, a i x ≠ 0) ∧ x ≠ 0 ∧ ∀ y : Vec 8 F, dot (zorn (canonicalSingularThree.mulVec x) y) z = 0}) := by
  let U := Submodule.span F {y : Vec 8 F | ∃ x : Vec 3 F,
    (∀ i, a i x ≠ 0) ∧ x ≠ 0 ∧ zorn (canonicalSingularThree.mulVec x) y = 0}
  let V := Submodule.span F {z : Vec 8 F | ∃ x : Vec 3 F,
    (∀ i, a i x ≠ 0) ∧ x ≠ 0 ∧ ∀ y : Vec 8 F, dot (zorn (canonicalSingularThree.mulVec x) y) z = 0}
  let e := singularThreeRightToOutputKernel (F := F)
  have hLe : U.map e.toLinearMap ≤ V := by
    change (Submodule.span F _).map e.toLinearMap ≤ V
    rw [Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨y,⟨x,hx,hx0,hxy⟩,rfl⟩
    exact Submodule.subset_span ⟨x,hx,hx0,canonical_singular_three_right_kernel_maps_to_output_kernel x y hx0 hxy⟩
  have hDim := Submodule.finrank_mono hLe
  rw [e.finrank_map_eq] at hDim
  exact (canonical_singular_three_generic_right_kernel_span a ha).trans hDim

end OctonionRank
