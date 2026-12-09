import OctonionRank.LowerBound.SpinFrame
import OctonionRank.LowerBound.ExactRankSum

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

theorem spin_invariant_twoSpace_is_copy_line
    (W : Submodule F (Vec 4 F × Vec 4 F))
    (hDim : finrank F W = 2)
    (hTop : ∀ u v, (u,v) ∈ W → (u,0) ∈ W)
    (hBottom : ∀ u v, (u,v) ∈ W → (0,v) ∈ W)
    (hFlip : ∀ u v, (u,v) ∈ W → (v,u) ∈ W) :
    ∃ u : Vec 4 F, u ≠ 0 ∧ W = (Submodule.span F {u}).prod (Submodule.span F {u}) := by
  have hW : W ≠ ⊥ := by
    intro h
    rw [h,finrank_bot] at hDim
    omega
  obtain ⟨⟨a,b⟩,hw,h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
  have he : ∃ u : Vec 4 F, u ≠ 0 ∧ (u,0) ∈ W := by
    by_cases ha : a = 0
    · have hb : b ≠ 0 := fun h => h0 (Prod.ext ha h)
      exact ⟨b,hb,hFlip 0 b (hBottom a b hw)⟩
    · exact ⟨a,ha,hTop a b hw⟩
  obtain ⟨u,hu,hTopu⟩ := he
  have hBottomu : (0,u) ∈ W := hFlip u 0 hTopu
  let U := Submodule.span F {u}
  refine ⟨u,hu,Eq.symm (Submodule.eq_of_le_of_finrank_le ?_ ?_)⟩
  · rintro ⟨x,y⟩ hxy
    have hx : x ∈ U := hxy.1
    have hy : y ∈ U := hxy.2
    rw [Submodule.mem_span_singleton] at hx hy
    obtain ⟨s,rfl⟩ := hx
    obtain ⟨t,rfl⟩ := hy
    have ha := W.smul_mem s hTopu
    have hb := W.smul_mem t hBottomu
    simpa [Prod.smul_mk,Prod.mk_add_mk] using W.add_mem ha hb
  · let e : (U.prod U) ≃ₗ[F] (U × U) := {
      toFun := fun w => (⟨w.1.1,w.2.1⟩,⟨w.1.2,w.2.2⟩)
      invFun := fun w => ⟨(w.1.1,w.2.1),⟨w.1.2,w.2.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
    }
    rw [hDim]
    change 2 ≤ finrank F (U.prod U)
    rw [e.finrank_eq,Module.finrank_prod]
    change 2 ≤ finrank F (Submodule.span F {u}) + finrank F (Submodule.span F {u})
    rw [finrank_span_singleton hu]

/-- If four groups resolve the identity and each group has rank two in
its second and output factors, the slice family preserves the four
output spaces. -/
theorem grouped_spin_slices_preserve_identity_summands
    {ι : Type*} {κ : ι → Type*} [Fintype ι] [DecidableEq ι] (hι : Fintype.card ι = 4)
    [∀ i, AddCommGroup (κ i)] [∀ i, Module F (κ i)]
    (B : (i : ι) → (Vec 4 F × Vec 4 F) →ₗ[F] κ i)
    (C : (i : ι) → κ i →ₗ[F] (Vec 4 F × Vec 4 F))
    (hrB : ∀ i, finrank F (B i).range ≤ 2) (hrC : ∀ i, finrank F (C i).range ≤ 2)
    (D : (i : ι) → κ i →ₗ[F] κ i)
    (hId : ∀ w, w = ∑ i, C i (D i (B i w))) :
    (∀ i, finrank F (C i).range = 2) ∧
      (∀ i j, i ≠ j → ∀ w ∈ (C j).range, B i w = 0) ∧
      ∀ (E : (i : ι) → κ i →ₗ[F] κ i) (j : ι) (w : Vec 4 F × Vec 4 F),
        w ∈ (C j).range → (∑ i, C i (E i (B i w))) ∈ (C j).range := by
  classical
  let A (i : ι) := (C i).comp ((D i).comp (B i))
  have hDim : finrank F (Vec 4 F × Vec 4 F) = 8 := by
    simp [Module.finrank_prod,Module.finrank_fintype_fun_eq_card]
  have hSub (i : ι) : (A i).range ≤ (C i).range := LinearMap.range_comp_le_range _ _
  have hAR (i : ι) : finrank F (A i).range ≤ 2 := (Submodule.finrank_mono (hSub i)).trans (hrC i)
  have hA : ∑ i, finrank F (A i).range ≤ finrank F (Vec 4 F × Vec 4 F) := by
    calc
      ∑ i, finrank F (A i).range ≤ ∑ _ : ι, 2 := Finset.sum_le_sum (fun i _ => hAR i)
      _ = _ := by simp [hι,hDim]
  have hSum (w : Vec 4 F × Vec 4 F) : (LinearEquiv.refl F _) w = ∑ i, A i w := hId w
  have hDimSum := finrank_le_sum_ranges_of_sum_equiv
    (LinearEquiv.refl F (Vec 4 F × Vec 4 F)) A hSum
  rw [hDim] at hDimSum
  have hTwo (i : ι) : finrank F (A i).range = 2 := by
    by_contra h
    have hl : finrank F (A i).range ≤ 1 := by have := hAR i; omega
    have hRest : ∑ j ∈ Finset.univ.erase i, finrank F (A j).range ≤
        ∑ _ ∈ Finset.univ.erase i, 2 := Finset.sum_le_sum (fun j _ => hAR j)
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,hι] at hRest
    have he := Finset.sum_erase_add (Finset.univ : Finset ι) (fun j => finrank F (A j).range)
      (Finset.mem_univ i)
    omega
  have hRanges (i : ι) : (A i).range = (C i).range :=
    Submodule.eq_of_le_of_finrank_le (hSub i) (by rw [hTwo]; exact hrC i)
  have hC (i : ι) : finrank F (C i).range = 2 := by rw [← hRanges,hTwo]
  have hFactorInj (i : ι) : Function.Injective (((C i).comp (D i)).domRestrict (B i).range) := by
    let g := ((C i).comp (D i)).domRestrict (B i).range
    have hr : g.range = (A i).range := by
      ext u
      constructor
      · rintro ⟨v,rfl⟩
        obtain ⟨w,hw⟩ := v.2
        exact ⟨w,congrArg ((C i).comp (D i)) hw⟩
      · rintro ⟨v,rfl⟩
        exact ⟨⟨B i v,⟨v,rfl⟩⟩,rfl⟩
    have hDimG := g.finrank_range_add_finrank_ker
    rw [hr,hTwo] at hDimG
    have hKer : finrank F g.ker = 0 := by have := hrB i; omega
    exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hKer)
  have hZero (i j : ι) (hij : i ≠ j) (w : Vec 4 F × Vec 4 F) (hw : w ∈ (C j).range) :
      B i w = 0 := by
    have hw' : w ∈ (A j).range := (hRanges j).symm ▸ hw
    have h := inverse_kills_cross_labels_of_exact_rank_sum
      (LinearEquiv.refl F (Vec 4 F × Vec 4 F)) A hSum hA i j hij w hw'
    let g := ((C i).comp (D i)).domRestrict (B i).range
    have he : g (⟨B i w,⟨w,rfl⟩⟩ : (B i).range) = g 0 := h.trans (map_zero g).symm
    exact congrArg Subtype.val (hFactorInj i he)
  refine ⟨hC,hZero,fun E j w hw => ?_⟩
  rw [Finset.sum_eq_single j]
  · exact ⟨_,rfl⟩
  · intro i _ hi
    simp [hZero i j hi w hw]
  · simp

end OctonionRank
