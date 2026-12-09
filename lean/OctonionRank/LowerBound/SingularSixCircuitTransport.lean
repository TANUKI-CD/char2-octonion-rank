import OctonionRank.LowerBound.SingularTransport
import OctonionRank.LowerBound.SingularThree
import OctonionRank.LowerBound.EightLabelSlices

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

/-- The inverse autotopy. -/
def ZornAutotopy.symm (g : ZornAutotopy F) : ZornAutotopy F where
  first := g.first.symm
  second := g.second.symm
  output := g.output.symm
  law x y := by
    apply g.output.injective
    rw [LinearEquiv.apply_symm_apply,← g.law,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]

/-- Coefficient vector of the covector `x ↦ dot a (e x)`. -/
def coefficientPullback (e : Vec 8 F →ₗ[F] Vec 8 F) (a : Vec 8 F) : Vec 8 F :=
  fun j => dot a (e (Pi.single j 1))

theorem dot_coefficientPullback (e : Vec 8 F →ₗ[F] Vec 8 F) (a x : Vec 8 F) :
    dot (coefficientPullback e a) x = dot a (e x) := by
  have hx : e x = ∑ j, x j • e (Pi.single j 1) := by
    have h : x = ∑ j, x j • (Pi.single j 1 : Vec 8 F) := by
      funext i
      simp [Finset.sum_apply,Pi.single_apply]
    conv_lhs => rw [h]
    simp only [map_sum,map_smul]
  rw [hx]
  simp only [dot,coefficientPullback,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The pullback as a linear map on coefficient vectors. -/
def coefficientPullbackLinear (e : Vec 8 F →ₗ[F] Vec 8 F) : Vec 8 F →ₗ[F] Vec 8 F where
  toFun := coefficientPullback e
  map_add' a b := by
    funext j
    simp [coefficientPullback,dot,add_mul,Finset.sum_add_distrib]
  map_smul' s a := by
    funext j
    simp [coefficientPullback,dot,Finset.mul_sum,mul_assoc]

theorem coefficientPullback_injective (e : Vec 8 F ≃ₗ[F] Vec 8 F) :
    Function.Injective (coefficientPullbackLinear (F := F) e.toLinearMap) := by
  rw [← LinearMap.ker_eq_bot]
  refine le_antisymm (fun a ha => ?_) bot_le
  have h (x : Vec 8 F) : dot a (e x) = 0 := by
    change dot a (e.toLinearMap x) = 0
    rw [← dot_coefficientPullback]
    have ha' : coefficientPullback e.toLinearMap a = 0 := ha
    rw [ha']
    simp [dot]
  have hz : a = 0 := by
    funext i
    have hi := h (e.symm (Pi.single i 1))
    rw [LinearEquiv.apply_symm_apply] at hi
    simpa [dot,Pi.single_apply] using hi
  rw [hz]
  exact Submodule.zero_mem _

/-- Transport of a decomposition of the Zorn tensor by an autotopy: the new first,
second, and output coefficients evaluate through the autotopy components. -/
def Decomposition.autotopyTransport {r : ℕ} (d : Decomposition (zornTensor : Tensor 8 8 8 F) r)
    (g : ZornAutotopy F) : Decomposition (zornTensor : Tensor 8 8 8 F) r :=
  Decomposition.ofEval (fun t => coefficientPullback g.first.toLinearMap (d.a t))
    (fun t => coefficientPullback g.second.toLinearMap (d.b t)) (fun t => g.output.symm (d.c t)) (by
      intro x y
      rw [eval_zornTensor]
      have h := congrArg g.output.symm (g.law x y)
      rw [LinearEquiv.symm_apply_apply,← eval_zornTensor,d.eval_eq] at h
      rw [← h]
      funext o
      have hs : (fun o => ∑ t, dot (d.a t) (g.first x) * dot (d.b t) (g.second y) * d.c t o) =
          ∑ t, (dot (d.a t) (g.first x) * dot (d.b t) (g.second y)) • d.c t := by
        funext o
        simp [Finset.sum_apply]
      rw [hs,map_sum]
      simp only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,dot_coefficientPullback]
      rfl)

theorem autotopyTransport_a_eq {r : ℕ} (d : Decomposition (zornTensor : Tensor 8 8 8 F) r)
    (g : ZornAutotopy F) :
    (d.autotopyTransport g).a = fun t => coefficientPullbackLinear g.first.toLinearMap (d.a t) := rfl

theorem autotopyTransport_b_eq {r : ℕ} (d : Decomposition (zornTensor : Tensor 8 8 8 F) r)
    (g : ZornAutotopy F) :
    (d.autotopyTransport g).b = fun t => coefficientPullbackLinear g.second.toLinearMap (d.b t) := rfl

theorem autotopyTransport_c_eq {r : ℕ} (d : Decomposition (zornTensor : Tensor 8 8 8 F) r)
    (g : ZornAutotopy F) :
    (d.autotopyTransport g).c = fun t => g.output.symm.toLinearMap (d.c t) := rfl

theorem autotopyTransport_a {r : ℕ} (d : Decomposition (zornTensor : Tensor 8 8 8 F) r)
    (g : ZornAutotopy F) (t : Fin r) (x : Vec 8 F) :
    dot ((d.autotopyTransport g).a t) x = dot (d.a t) (g.first x) := by
  rw [autotopyTransport_a_eq]
  exact dot_coefficientPullback _ _ _

theorem autotopyTransport_b {r : ℕ} (d : Decomposition (zornTensor : Tensor 8 8 8 F) r)
    (g : ZornAutotopy F) (t : Fin r) (y : Vec 8 F) :
    dot ((d.autotopyTransport g).b t) y = dot (d.b t) (g.second y) := by
  rw [autotopyTransport_b_eq]
  exact dot_coefficientPullback _ _ _

theorem autotopyTransport_c {r : ℕ} (d : Decomposition (zornTensor : Tensor 8 8 8 F) r)
    (g : ZornAutotopy F) (t : Fin r) :
    (d.autotopyTransport g).c t = g.output.symm (d.c t) := by
  rw [autotopyTransport_c_eq]
  rfl

theorem autotopyTransport_finrank_a {r : ℕ} (d : Decomposition (zornTensor : Tensor 8 8 8 F) r)
    (g : ZornAutotopy F) (S : Finset (Fin r)) :
    finrank F (labelSpan (F := F) (d.autotopyTransport g).a S) = finrank F (labelSpan (F := F) d.a S) := by
  rw [autotopyTransport_a_eq]
  exact finrank_labelSpan_unchanged_of_injective d.a S _ (coefficientPullback_injective g.first)

theorem autotopyTransport_finrank_b {r : ℕ} (d : Decomposition (zornTensor : Tensor 8 8 8 F) r)
    (g : ZornAutotopy F) (S : Finset (Fin r)) :
    finrank F (labelSpan (F := F) (d.autotopyTransport g).b S) = finrank F (labelSpan (F := F) d.b S) := by
  rw [autotopyTransport_b_eq]
  exact finrank_labelSpan_unchanged_of_injective d.b S _ (coefficientPullback_injective g.second)

theorem autotopyTransport_finrank_c {r : ℕ} (d : Decomposition (zornTensor : Tensor 8 8 8 F) r)
    (g : ZornAutotopy F) (S : Finset (Fin r)) :
    finrank F (labelSpan (F := F) (d.autotopyTransport g).c S) = finrank F (labelSpan (F := F) d.c S) := by
  rw [autotopyTransport_c_eq]
  exact finrank_labelSpan_unchanged_of_injective d.c S g.output.symm.toLinearMap g.output.symm.injective

theorem autotopyTransport_labelKernel_a {r : ℕ} (d : Decomposition (zornTensor : Tensor 8 8 8 F) r)
    (g : ZornAutotopy F) (S : Finset (Fin r)) :
    labelKernel (d.autotopyTransport g).a S = (labelKernel d.a S).comap g.first.toLinearMap := by
  ext x
  simp only [mem_labelKernel,Submodule.mem_comap,autotopyTransport_a]
  rfl

/-- The canonical totally singular three-space `⟨e₀,e₁,e₂⟩`. -/
def canonicalSingularThreeSpace : Submodule F (Vec 8 F) :=
  LinearMap.range (canonicalSingularThree : Matrix (Fin 8) (Fin 3) F).mulVecLin

theorem mem_canonicalSingularThreeSpace (x : Vec 8 F) :
    x ∈ (canonicalSingularThreeSpace : Submodule F (Vec 8 F)) ↔
      x 3 = 0 ∧ x 4 = 0 ∧ x 5 = 0 ∧ x 6 = 0 ∧ x 7 = 0 := by
  constructor
  · rintro ⟨v,rfl⟩
    change canonicalSingularThree.mulVec v 3 = 0 ∧ canonicalSingularThree.mulVec v 4 = 0 ∧
      canonicalSingularThree.mulVec v 5 = 0 ∧ canonicalSingularThree.mulVec v 6 = 0 ∧
      canonicalSingularThree.mulVec v 7 = 0
    rw [canonicalSingularThree_mulVec]
    simp
  · rintro ⟨h3,h4,h5,h6,h7⟩
    refine ⟨![x 0,x 1,x 2],?_⟩
    change canonicalSingularThree.mulVec _ = x
    rw [canonicalSingularThree_mulVec]
    funext i
    fin_cases i <;> simp [h3,h4,h5,h6,h7]

theorem canonicalSingularThreeSpace_finrank :
    finrank F (canonicalSingularThreeSpace : Submodule F (Vec 8 F)) = 3 := by
  have hA : Function.Injective (canonicalSingularThree : Matrix (Fin 8) (Fin 3) F).mulVecLin := by
    intro x y he
    change canonicalSingularThree.mulVec x = canonicalSingularThree.mulVec y at he
    rw [canonicalSingularThree_mulVec,canonicalSingularThree_mulVec] at he
    funext i
    fin_cases i
    · exact congrFun he 0
    · exact congrFun he 1
    · exact congrFun he 2
  rw [canonicalSingularThreeSpace,LinearMap.finrank_range_of_inj hA,Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin]

theorem canonicalSingularThreeSpace_totallySingular :
    TotallySingular (canonicalSingularThreeSpace : Submodule F (Vec 8 F)) := by
  intro x hx
  obtain ⟨_,h4,h5,h6,h7⟩ := (mem_canonicalSingularThreeSpace x).mp hx
  simp [zornNorm,h4,h5,h6,h7]

/-- Every totally singular three-space is the image of the canonical one under the first
component of an autotopy. -/
theorem zorn_singular_three_canonical_autotopy (W : Submodule F (Vec 8 F))
    (hW : finrank F W = 3) (hWN : TotallySingular W) :
    ∃ g : ZornAutotopy F, W.map g.first.toLinearMap = canonicalSingularThreeSpace := by
  have hTop : ZornPolarRegular (⊤ : Submodule F (Vec 8 F)) := by
    intro x _ hx
    obtain ⟨y,hy⟩ := exists_polar_eq_one hx
    exact ⟨y,Submodule.mem_top,hy⟩
  obtain ⟨l,hl,hRange⟩ := zorn_reflectionProduct_maps_singular_subspaces ⊤ W canonicalSingularThreeSpace
    hTop le_top le_top hWN canonicalSingularThreeSpace_totallySingular
    (hW.trans canonicalSingularThreeSpace_finrank.symm)
  let c : Vec 8 F := ![0,0,0,1,0,0,1,0]
  have hc : zornNorm c ≠ 0 := by simp [c,zornNorm]
  have hFix (x : Vec 8 F) (hx : x ∈ (canonicalSingularThreeSpace : Submodule F (Vec 8 F))) :
      zornReflection c x = x := by
    obtain ⟨h3,h4,h5,h6,h7⟩ := (mem_canonicalSingularThreeSpace x).mp hx
    have hp : zornPolar c x = 0 := by simp [zornPolar,c,h3,h4,h5,h6,h7]
    simp [zornReflection,hp]
  by_cases hEven : l.length % 2 = 0
  · obtain ⟨g,hg⟩ := zorn_autotopy_of_even_reflectionProduct l (fun a ha => (hl a ha).2) hEven
    refine ⟨g,?_⟩
    rw [← hRange]
    ext x
    simp only [Submodule.mem_map]
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y,hy,by rw [zornReflectionProductLinear_apply]; exact (hg y).symm⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y,hy,by rw [zornReflectionProductLinear_apply]; exact hg y⟩
  · have hl' : ∀ a ∈ l ++ [c], zornNorm a ≠ 0 := by
      intro a ha
      rcases List.mem_append.mp ha with h | h
      · exact (hl a h).2
      · rw [List.mem_singleton.mp h]; exact hc
    obtain ⟨g,hg⟩ := zorn_autotopy_of_even_reflectionProduct (l ++ [c]) hl' (by simp; omega)
    refine ⟨g,?_⟩
    rw [← hRange]
    have hEq (y : Vec 8 F) (hy : y ∈ W) : g.first y = zornReflectionProductLinear l y := by
      rw [hg,reflectionProduct_append,zornReflectionProductLinear_apply]
      change zornReflection c (zornReflectionProduct l y) = _
      apply hFix
      rw [← hRange,← zornReflectionProductLinear_apply]
      exact Submodule.mem_map_of_mem hy
    ext x
    simp only [Submodule.mem_map]
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y,hy,(hEq y hy).symm⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y,hy,hEq y hy⟩

/-- A decomposition and a six-label set whose first annihilator is a totally singular three-space
can be transported so that this annihilator becomes the canonical three-space, preserving all
label span ranks. -/
theorem zorn_transport_singular_three_to_canonical {r : ℕ}
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) r) (S : Finset (Fin r))
    (hW : finrank F (labelKernel d.a S) = 3) (hWN : TotallySingular (labelKernel d.a S)) :
    ∃ d' : Decomposition (zornTensor : Tensor 8 8 8 F) r,
      labelKernel d'.a S = canonicalSingularThreeSpace ∧
      ∀ T : Finset (Fin r),
        finrank F (labelSpan (F := F) d'.a T) = finrank F (labelSpan (F := F) d.a T) ∧
        finrank F (labelSpan (F := F) d'.b T) = finrank F (labelSpan (F := F) d.b T) ∧
        finrank F (labelSpan (F := F) d'.c T) = finrank F (labelSpan (F := F) d.c T) := by
  obtain ⟨g,hg⟩ := zorn_singular_three_canonical_autotopy _ hW hWN
  refine ⟨d.autotopyTransport g.symm,?_,fun T => ⟨autotopyTransport_finrank_a d g.symm T,
    autotopyTransport_finrank_b d g.symm T,autotopyTransport_finrank_c d g.symm T⟩⟩
  rw [autotopyTransport_labelKernel_a,← hg]
  ext x
  simp only [Submodule.mem_comap,Submodule.mem_map]
  constructor
  · intro hx
    exact ⟨_,hx,LinearEquiv.apply_symm_apply g.first x⟩
  · rintro ⟨y,hy,rfl⟩
    change g.first.symm (g.first y) ∈ _
    rwa [LinearEquiv.symm_apply_apply]

end OctonionRank
