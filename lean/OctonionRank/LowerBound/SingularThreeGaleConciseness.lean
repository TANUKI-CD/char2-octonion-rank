import OctonionRank.LowerBound.SingularThreeGenericKernels
import OctonionRank.LowerBound.GaleGroupRankBounds
import OctonionRank.LowerBound.SingularSixDisjointSupports

namespace OctonionRank

open Module
open scoped Classical

variable {F : Type*} [Field F] [Infinite F]

theorem generic_kernel_point_avoiding_other_linear_forms {V κ : Type*}
    [AddCommGroup V] [Module F V] [Module.Finite F V] [Fintype κ]
    (hV : 2 ≤ finrank F V) (a : κ → V →ₗ[F] F)
    (ha : ∀ i, a i ≠ 0) (hSep : ∀ i j, i ≠ j → ∀ s : F, a i ≠ s • a j) (j : κ) :
    ∃ x : V, x ≠ 0 ∧ ∀ i, a i x = 0 ↔ i = j := by
  classical
  let K := (a j).ker
  let b (i : {i : κ // i ≠ j}) := (a i.1).domRestrict K
  have hb (i : {i : κ // i ≠ j}) : b i ≠ 0 := by
    obtain ⟨y,hy,hy0⟩ := nonproportional_linear_forms_have_separating_evaluation (a i.1) (a j)
      (ha j) (hSep i.1 j i.2)
    intro h
    exact hy (LinearMap.congr_fun h ⟨y,LinearMap.mem_ker.mpr hy0⟩)
  have hDim := (a j).finrank_range_add_finrank_ker
  have hRange := (a j).range.finrank_le
  rw [Module.finrank_self] at hRange
  change finrank F (a j).range + finrank F K = finrank F V at hDim
  have hNonzero : 0 < finrank F K := by omega
  obtain ⟨x,hx,hxN⟩ : ∃ x : K, (∀ i, b i x ≠ 0) ∧ x ≠ 0 := by
    by_contra! h
    have hSpan := span_of_common_nonzero_evaluations b hb
    have hZero : Submodule.span F {x : K | ∀ i, b i x ≠ 0} ≤ ⊥ :=
      Submodule.span_le.mpr (fun x hx => (Submodule.mem_bot F).mpr (h x hx))
    rw [hSpan,top_le_iff] at hZero
    rw [← finrank_top,← hZero,finrank_bot] at hNonzero
    exact Nat.lt_irrefl _ hNonzero
  refine ⟨x.1,fun h => hxN (Subtype.ext h),fun i => ?_⟩
  by_cases h : i = j
  · subst i
    exact ⟨fun _ => rfl,fun _ => x.2⟩
  · exact ⟨fun he => (hx ⟨i,h⟩ he).elim,fun h' => (h h').elim⟩

omit [Infinite F] in
theorem zorn_null_slice_derivative_maps_kernel_into_image
    (p q : Vec 8 F) (hp : p ≠ 0) (hp0 : zornNorm p = 0) (hPolar : zornPolar p q = 0)
    (y : Vec 8 F) (hy : zorn p y = 0) :
    zorn q y ∈ (zornLeft p).range := by
  have hy' : y ∈ (zornLeft p).ker := hy
  rw [zornLeft_ker_eq_range_conjugate hp hp0] at hy'
  obtain ⟨w,hw⟩ := hy'
  change zorn (zornConjugate p) w = y at hw
  refine ⟨-(zorn (zornConjugate q) w),?_⟩
  rw [map_neg]
  have h := zorn_reverse_polarized_composition q p w
  rw [zornPolar_symm q p,hPolar,zero_smul,hw] at h
  exact (eq_neg_of_add_eq_zero_left h).symm

set_option maxHeartbeats 900000 in
theorem canonical_singular_three_twelve_term_factors_not_both_full {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (hι : Fintype.card ι = 12) (g : ι → κ) (a : κ → Vec 3 F →ₗ[F] F)
    (ha : ∀ i, a i ≠ 0) (hSep : ∀ i j, i ≠ j → ∀ s : F, a i ≠ s • a j)
    (B : Vec 8 F →ₗ[F] (ι → F)) (C : (ι → F) →ₗ[F] Vec 8 F)
    (hFactor : ∀ x : Vec 3 F, zornLeft (canonicalSingularThree.mulVec x) =
      C.comp ((termDiagonal (fun i => a (g i) x)).comp B)) :
    ¬ (Function.Injective B ∧ Function.Surjective C) := by
  intro hFull
  obtain ⟨hB,hC⟩ := hFull
  let W := (canonicalSingularThree : Matrix (Fin 8) (Fin 3) F).mulVecLin
  have hW0 (x : Vec 3 F) : zornNorm (W x) = 0 := by
    change zornNorm (canonicalSingularThree.mulVec x) = 0
    rw [canonicalSingularThree_mulVec]
    simp [zornNorm]
  have hWN (x : Vec 3 F) (hx : x ≠ 0) : W x ≠ 0 := by
    intro h
    apply hx
    have he : canonicalSingularThree.mulVec x = 0 := h
    rw [canonicalSingularThree_mulVec] at he
    funext i
    fin_cases i
    · exact congrFun he 0
    · exact congrFun he 1
    · exact congrFun he 2
  have hPolar (x y : Vec 3 F) : zornPolar (W x) (W y) = 0 := by
    have h := zornNorm_polar (W x) (W y)
    rw [← map_add,hW0,hW0,hW0] at h
    simpa using h.symm
  have hKerC : finrank F C.ker = 4 := by
    have h := C.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hC,finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_fin,
      Module.finrank_fintype_fun_eq_card,hι] at h
    omega
  have hCut := grouped_gale_projection_equality_of_simple_root_at_each_group B C hB g (fun j => by
    obtain ⟨x,hx,hRoot⟩ := generic_kernel_point_avoiding_other_linear_forms (by
      rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin]; decide) a ha hSep j
    obtain ⟨y,hy⟩ := nonzero_linear_form_has_nonzero_evaluation (a j) (ha j)
    refine ⟨fun i => a (g i) x,fun i => a (g i) y,fun i => (hRoot (g i)).symm,
      fun i hi => by change a (g i) y ≠ 0; rwa [hi],?_ ,?_⟩
    · intro u hu
      have pFact : C.comp ((termDiagonal (fun i => a (g i) x)).comp B) = zornLeft (W x) := (hFactor x).symm
      have qFact : C.comp ((termDiagonal (fun i => a (g i) y)).comp B) = zornLeft (W y) := (hFactor y).symm
      change (C.comp ((termDiagonal (fun i => a (g i) x)).comp B)) u = 0 at hu
      rw [pFact] at hu
      change (C.comp ((termDiagonal (fun i => a (g i) y)).comp B)) u ∈ _ 
      rw [pFact,qFact]
      exact zorn_null_slice_derivative_maps_kernel_into_image (W x) (W y) (hWN x hx) (hW0 x) (hPolar x y) u hu
    · rw [← hFactor,hKerC]
      have h := (zornLeft (W x)).finrank_range_add_finrank_ker
      rw [zornLeft_four_at_null (hWN x hx) (hW0 x),Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at h
      exact Nat.add_left_cancel h)
  have hGale := grouped_gale_projection_ranks_sum_eq_label_count B C g hCut
  rw [hι] at hGale
  let P := {x : Vec 3 F // (∀ j, a j x ≠ 0) ∧ x ≠ 0}
  let v (x : P) (j : κ) := a j x.1
  let L (x : P) := zornLeft (W x.1)
  have hL (x : P) : L x = C.comp ((termDiagonal (fun i => v x (g i))).comp B) := hFactor x.1
  have hRight := span_of_sliced_kernels_bounded_by_group_projection_ranks B C hB g v (fun x j => x.2.1 j) L hL
  have hRightSpan : {y : Vec 8 F | ∃ x : P, y ∈ (L x).ker} =
      {y : Vec 8 F | ∃ x : Vec 3 F, (∀ j, a j x ≠ 0) ∧ x ≠ 0 ∧ zorn (canonicalSingularThree.mulVec x) y = 0} := by
    ext u
    exact ⟨fun ⟨x,hx⟩ => ⟨x.1,x.2.1,x.2.2,hx⟩,fun ⟨x,hx,hx0,hxu⟩ => ⟨⟨x,hx,hx0⟩,hxu⟩⟩
  rw [hRightSpan] at hRight
  have hLo := (canonical_singular_three_generic_right_kernel_span a ha).trans hRight
  have hDual (x : P) : (L x).dualMap =
      (dualTermOutput B).comp ((termDiagonal (fun i => v x (g i))).comp (dualTermInput C)) := by
    rw [hL,dual_weighted_slice_factorization]
  have hLeft := span_of_sliced_kernels_bounded_by_group_projection_ranks (dualTermInput C) (dualTermOutput B)
    (dual_term_input_injective C hC) g v (fun x j => x.2.1 j) (fun x => (L x).dualMap) hDual
  let e := termCoordinateDual (F := F) (ι := Fin 8)
  let V := Submodule.span F {z : Vec 8 F | ∃ x : Vec 3 F, (∀ j, a j x ≠ 0) ∧ x ≠ 0 ∧
    ∀ y : Vec 8 F, dot (zorn (canonicalSingularThree.mulVec x) y) z = 0}
  have hLeftMap : V.map e.toLinearMap ≤ Submodule.span F {φ : Dual F (Vec 8 F) | ∃ x : P, φ ∈ (L x).dualMap.ker} := by
    change (Submodule.span F _).map e.toLinearMap ≤ _
    rw [Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨z,⟨x,hx,hx0,h⟩,rfl⟩
    refine Submodule.subset_span ⟨⟨x,hx,hx0⟩,LinearMap.mem_ker.mpr ?_⟩
    apply LinearMap.ext
    intro y
    change e z (zorn (canonicalSingularThree.mulVec x) y) = 0
    rw [show e z = dotLinear z from term_coordinate_dual_eq_dot z]
    change dot z (zorn (canonicalSingularThree.mulVec x) y) = 0
    simpa only [dot,mul_comm] using h y
  have hLeftDim := Submodule.finrank_mono hLeftMap
  rw [e.finrank_map_eq] at hLeftDim
  have hHi := (canonical_singular_three_generic_output_kernel_span a ha).trans (hLeftDim.trans hLeft)
  omega

theorem canonical_singular_three_twelve_weights_not_both_full {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hι : Fintype.card ι = 12) (ell : ι → Vec 3 F →ₗ[F] F) (ha : ∀ i, ell i ≠ 0)
    (B : Vec 8 F →ₗ[F] (ι → F)) (C : (ι → F) →ₗ[F] Vec 8 F)
    (hFactor : ∀ x : Vec 3 F, zornLeft (canonicalSingularThree.mulVec x) =
      C.comp ((termDiagonal (fun i => ell i x)).comp B)) :
    ¬ (Function.Injective B ∧ Function.Surjective C) := by
  classical
  rintro ⟨hB,hC⟩
  obtain ⟨v,hv⟩ := finite_nonzero_forms_avoid_zeros ell Finset.univ (fun i _ => ha i)
  let s (i : ι) := ell i v
  have hs (i : ι) : s i ≠ 0 := hv i (Finset.mem_univ i)
  let n (i : ι) : Vec 3 F →ₗ[F] F := (s i)⁻¹ • ell i
  let K := (Finset.univ : Finset ι).image n
  let g (i : ι) : K := ⟨n i,Finset.mem_image_of_mem n (Finset.mem_univ i)⟩
  let a (i : K) : Vec 3 F →ₗ[F] F := i.1
  have hNorm (i : ι) : n i v = 1 := by
    change (s i)⁻¹ * s i = 1
    exact inv_mul_cancel₀ (hs i)
  have hNorm' (i : K) : a i v = 1 := by
    obtain ⟨j,_,h⟩ := Finset.mem_image.mp i.2
    change i.1 v = 1
    rw [← h,hNorm]
  have hNonzero (i : K) : a i ≠ 0 := fun h => one_ne_zero ((hNorm' i).symm.trans (LinearMap.congr_fun h v))
  have hSep (i j : K) (hij : i ≠ j) (t : F) : a i ≠ t • a j := by
    intro h
    have he := LinearMap.congr_fun h v
    change a i v = t * a j v at he
    rw [hNorm',hNorm',mul_one] at he
    rw [← he,one_smul] at h
    exact hij (Subtype.ext h)
  let D := termDiagonalEquiv s hs
  let B' := D.toLinearMap.comp B
  have hB' : Function.Injective B' := D.injective.comp hB
  have hFactor' (x : Vec 3 F) : zornLeft (canonicalSingularThree.mulVec x) =
      C.comp ((termDiagonal (fun i => a (g i) x)).comp B') := by
    rw [hFactor]
    apply LinearMap.ext
    intro y
    change C (termDiagonal (fun i => ell i x) (B y)) = C (termDiagonal (fun i => a (g i) x) (B' y))
    congr 1
    funext i
    change ell i x * B y i = ((s i)⁻¹ * ell i x) * (s i * B y i)
    have h (u w t : F) : (t⁻¹ * u) * (t * w) = (t⁻¹ * t) * (u * w) := by ring
    rw [h,inv_mul_cancel₀ (hs i),one_mul]
  exact canonical_singular_three_twelve_term_factors_not_both_full hι g a hNonzero hSep B' C hFactor'
    ⟨hB',hC⟩

noncomputable def zornPolarDualEquiv : Vec 8 F ≃ₗ[F] Dual F (Vec 8 F) :=
  (LinearEquiv.ofInvolutive polarDualCoordinatesLinear polarDualCoordinates_involutive).trans termCoordinateDual

omit [Infinite F] in
theorem zorn_polar_dual_equiv_apply (x y : Vec 8 F) : zornPolarDualEquiv x y = zornPolar x y := by
  change termCoordinateDual (polarDualCoordinates x) y = _
  rw [term_coordinate_dual_eq_dot]
  exact (zornPolar_eq_dot_polarDual x y).symm

omit [Infinite F] in
theorem zorn_left_conjugate_dual_factorization (p : Vec 8 F) :
    zornLeft (zornConjugate p) =
      zornPolarDualEquiv.symm.toLinearMap.comp ((zornLeft p).dualMap.comp zornPolarDualEquiv.toLinearMap) := by
  apply LinearMap.ext
  intro y
  apply zornPolarDualEquiv.injective
  rw [LinearMap.comp_apply,LinearMap.comp_apply]
  change zornPolarDualEquiv (zorn (zornConjugate p) y) =
    zornPolarDualEquiv (zornPolarDualEquiv.symm ((zornLeft p).dualMap (zornPolarDualEquiv y)))
  rw [LinearEquiv.apply_symm_apply]
  apply LinearMap.ext
  intro z
  change zornPolarDualEquiv (zorn (zornConjugate p) y) z = zornPolarDualEquiv y (zorn p z)
  rw [zorn_polar_dual_equiv_apply,zorn_polar_dual_equiv_apply,zorn_polar_adjoint,zornConjugate_involutive]

omit [Infinite F] in
theorem zorn_autotopy_transports_left_slice (g : ZornAutotopy F) (p : Vec 8 F) :
    zornLeft (g.first p) = g.output.toLinearMap.comp ((zornLeft p).comp g.second.symm.toLinearMap) := by
  apply LinearMap.ext
  intro y
  change zorn (g.first p) y = g.output (zorn p (g.second.symm y))
  rw [← g.law,g.second.apply_symm_apply]

omit [Infinite F] in
theorem zorn_reflection_product_preserves_full_weighted_factorization {ι P : Type*}
    [Fintype ι] [DecidableEq ι]
    (l : List (Vec 8 F)) (hl : ∀ a ∈ l, zornNorm a ≠ 0)
    (p : P → Vec 8 F) (weights : P → ι → F)
    (B : Vec 8 F →ₗ[F] (ι → F)) (C : (ι → F) →ₗ[F] Vec 8 F)
    (hB : Function.Injective B) (hC : Function.Surjective C)
    (h : ∀ x, zornLeft (p x) = C.comp ((termDiagonal (weights x)).comp B)) :
    ∃ B' : Vec 8 F →ₗ[F] (ι → F), ∃ C' : (ι → F) →ₗ[F] Vec 8 F,
      Function.Injective B' ∧ Function.Surjective C' ∧
      ∀ x, zornLeft (zornReflectionProduct l (p x)) = C'.comp ((termDiagonal (weights x)).comp B') := by
  induction l generalizing p B C with
  | nil => exact ⟨B,C,hB,hC,h⟩
  | cons a l ih =>
    have ha := hl a (List.mem_cons_self)
    let g := zornNormalizedMoufang a ha
    let D := zornPolarDualEquiv (F := F)
    let B' := (dualTermInput C).comp (D.toLinearMap.comp g.second.symm.toLinearMap)
    let C' := g.output.toLinearMap.comp (D.symm.toLinearMap.comp (dualTermOutput B))
    have hBi : Function.Injective B' :=
      (dual_term_input_injective C hC).comp (D.injective.comp g.second.symm.injective)
    have hCs : Function.Surjective C' :=
      g.output.surjective.comp (D.symm.surjective.comp
        ((LinearMap.dualMap_surjective_of_injective hB).comp termCoordinateDual.surjective))
    have he (x : P) : zornLeft (zornReflection a (p x)) =
        C'.comp ((termDiagonal (weights x)).comp B') := by
      rw [zornReflection_first _ _ ha,zorn_autotopy_transports_left_slice,zorn_left_conjugate_dual_factorization,
        h,dual_weighted_slice_factorization]
      apply LinearMap.ext
      intro y
      rfl
    exact ih (fun b hb => hl b (List.mem_cons_of_mem a hb)) (fun x => zornReflection a (p x)) B' C' hBi hCs he

set_option maxHeartbeats 850000 in
theorem zorn_totally_singular_three_twelve_weights_not_both_full {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hι : Fintype.card ι = 12)
    (M : Vec 3 F →ₗ[F] Vec 8 F) (hM : Function.Injective M) (hSing : TotallySingular M.range)
    (ell : ι → Vec 3 F →ₗ[F] F) (ha : ∀ i, ell i ≠ 0)
    (B : Vec 8 F →ₗ[F] (ι → F)) (C : (ι → F) →ₗ[F] Vec 8 F)
    (hFactor : ∀ x : Vec 3 F, zornLeft (M x) =
      C.comp ((termDiagonal (fun i => ell i x)).comp B)) :
    ¬ (Function.Injective B ∧ Function.Surjective C) := by
  rintro ⟨hB,hC⟩
  let A := (canonicalSingularThree : Matrix (Fin 8) (Fin 3) F).mulVecLin
  have hA : Function.Injective A := by
    intro x y he
    change canonicalSingularThree.mulVec x = canonicalSingularThree.mulVec y at he
    rw [canonicalSingularThree_mulVec,canonicalSingularThree_mulVec] at he
    funext i
    fin_cases i
    · exact congrFun he 0
    · exact congrFun he 1
    · exact congrFun he 2
  have hAN : TotallySingular A.range := by
    rintro _ ⟨x,rfl⟩
    change zornNorm (canonicalSingularThree.mulVec x) = 0
    rw [canonicalSingularThree_mulVec]
    simp [zornNorm]
  have hTop : ZornPolarRegular (⊤ : Submodule F (Vec 8 F)) := by
    intro x _ hx
    obtain ⟨y,hy⟩ := exists_polar_eq_one hx
    exact ⟨y,Submodule.mem_top,hy⟩
  have hDim : finrank F M.range = finrank F A.range :=
    (LinearMap.finrank_range_of_inj hM).trans (LinearMap.finrank_range_of_inj hA).symm
  obtain ⟨l,hl,hRange⟩ := zorn_reflectionProduct_maps_singular_subspaces ⊤ M.range A.range
    hTop le_top le_top hSing hAN hDim
  let N := (zornReflectionProductLinear l).comp M
  have hN : Function.Injective N :=
    (zornReflectionProductLinear_injective l (fun a ha => (hl a ha).2)).comp hM
  have hNA : N.range = A.range := by
    change ((zornReflectionProductLinear l).comp M).range = A.range
    rw [LinearMap.range_comp,hRange]
  let e := (LinearEquiv.ofInjective A hA).trans
    ((LinearEquiv.ofEq A.range N.range hNA.symm).trans (LinearEquiv.ofInjective N hN).symm)
  have hEq (x : Vec 3 F) : N (e x) = A x := by
    have he : (LinearEquiv.ofInjective N hN) (e x) =
        (LinearEquiv.ofEq A.range N.range hNA.symm) ((LinearEquiv.ofInjective A hA) x) :=
      (LinearEquiv.ofInjective N hN).apply_symm_apply _
    exact congrArg Subtype.val he
  obtain ⟨B',C',hB',hC',h'⟩ := zorn_reflection_product_preserves_full_weighted_factorization l
    (fun a ha => (hl a ha).2) M (fun x i => ell i x) B C hB hC hFactor
  let ell' (i : ι) := (ell i).comp e.toLinearMap
  have hn (i : ι) : ell' i ≠ 0 := by
    intro h
    apply ha i
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := e.surjective x
    exact LinearMap.congr_fun h y
  apply canonical_singular_three_twelve_weights_not_both_full hι ell' hn B' C' _ ⟨hB',hC'⟩
  intro x
  have hh := h' (e x)
  rw [← zornReflectionProductLinear_apply] at hh
  change zornLeft (N (e x)) = _ at hh
  rwa [hEq] at hh

theorem zorn_twelve_label_singular_three_one_opposing_rank_at_most_seven
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (W : Submodule F (Vec 8 F))
    (hW : finrank F W = 3) (hWN : TotallySingular W)
    (hL : (subspaceSupport d.a W).card = 12) :
    let L := subspaceSupport d.a W
    finrank F (labelSpan (F := F) d.b L) ≤ 7 ∨ finrank F (labelSpan (F := F) d.c L) ≤ 7 := by
  classical
  dsimp only
  let L := subspaceSupport d.a W
  obtain ⟨A,hA,hInj⟩ := exists_basis_columns W hW
  let M := A.mulVecLin
  let B := conicTermInput d L
  let C := conicTermOutput d L
  let ell (i : L) := (dotLinear (d.a i.1)).comp M
  have hM : M.range = W := hA
  have hSing : TotallySingular M.range := by rwa [hM]
  have hN (i : L) : ell i ≠ 0 := by
    obtain ⟨w,hw,he⟩ := (mem_subspaceSupport _ _ _).mp i.2
    obtain ⟨x,rfl⟩ : w ∈ M.range := hM.symm ▸ hw
    exact fun hn => he (LinearMap.congr_fun hn x)
  have hFactor (x : Vec 3 F) : zornLeft (M x) = C.comp ((termDiagonal (fun i => ell i x)).comp B) := by
    symm
    exact conic_local_factorization d L (M x) (fun i hi => by
      by_contra hn
      exact hi ((mem_subspaceSupport _ _ _).mpr ⟨M x,hM ▸ LinearMap.mem_range_self _ _,hn⟩))
  have hNo := zorn_totally_singular_three_twelve_weights_not_both_full
    (Fintype.card_coe L |>.trans hL) M hInj hSing ell hN B C hFactor
  have hCR : C.range = labelSpan (F := F) d.c L := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      change conicTermOutput d L x ∈ _
      rw [conicTermOutput_apply]
      exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.1,i.2,rfl⟩))
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,hi,rfl⟩
      exact ⟨Pi.single ⟨i,hi⟩ 1,output_term_column_at_single d L ⟨i,hi⟩⟩
  let e := termCoordinateDual (F := F) (ι := Fin 8)
  have hRows : Set.range (fun i : L => (LinearMap.proj i).comp B) =
      e '' (d.b '' (L : Set (Fin 18))) := by
    have he (i : L) : (LinearMap.proj i).comp B = e (d.b i.1) :=
      (term_coordinate_dual_eq_dot (d.b i.1)).symm
    ext w
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨d.b i.1,⟨i.1,i.2,rfl⟩,(he i).symm⟩
    · rintro ⟨_,⟨i,hi,rfl⟩,rfl⟩
      exact ⟨⟨i,hi⟩,he ⟨i,hi⟩⟩
  have hBR : finrank F B.range = finrank F (labelSpan (F := F) d.b L) := by
    rw [← finrank_pi_rows_eq_finrank_range B,hRows]
    change finrank F (Submodule.span F (e.toLinearMap '' (d.b '' (L : Set (Fin 18))))) = _
    rw [← Submodule.map_span]
    exact e.finrank_map_eq _
  by_contra! hn
  apply hNo
  have h8 : finrank F (Vec 8 F) = 8 := by simp [Module.finrank_fintype_fun_eq_card]
  have hDim := B.finrank_range_add_finrank_ker
  rw [h8] at hDim
  have hLow := hn.1
  have hHigh := hn.2
  change 7 < finrank F (labelSpan (F := F) d.b L) at hLow
  change 7 < finrank F (labelSpan (F := F) d.c L) at hHigh
  rw [← hBR] at hLow
  rw [← hCR] at hHigh
  refine ⟨LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega)),?_⟩
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_of_le_of_finrank_le le_top
  rw [finrank_top,h8]
  omega

theorem zorn_eleven_labels_span_at_least_seven
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (S : Finset (Fin 18))
    (hS : 11 ≤ S.card) :
    7 ≤ finrank F (labelSpan (F := F) d.a S) ∧ 7 ≤ finrank F (labelSpan (F := F) d.b S) ∧
      7 ≤ finrank F (labelSpan (F := F) d.c S) := by
  have first (D : Decomposition (zornTensor : Tensor 8 8 8 F) 18) :
      7 ≤ finrank F (labelSpan (F := F) D.a S) := by
    by_contra! h
    have hDim := labelKernel_finrank D.a S
    have hSupport := zorn_two_subspace_support_lower D (labelKernel D.a S) (by omega)
    have hCard := Finset.card_le_card (subspaceSupport_labelKernel_subset D.a S)
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin] at hCard
    omega
  let D := d.toZornTrilinear.swapSecondThird.swapFirstSecond.toCoordinate
  let G := D.toZornTrilinear.swapSecondThird.swapFirstSecond.toCoordinate
  let f := zornOutputCycleInputEquiv (F := F)
  have hG : G.a = d.b := by
    funext i
    change polarDualCoordinates (zornConjugate (zornConjugate (polarDualCoordinates (d.b i)))) = d.b i
    rw [zornConjugate_involutive,polarDualCoordinates_involutive]
  have hD : finrank F (labelSpan (F := F) D.a S) = finrank F (labelSpan (F := F) d.c S) :=
    finrank_labelSpan_unchanged_of_injective d.c S f.symm.toLinearMap f.symm.injective
  exact ⟨first d,hG ▸ first G,(first D).trans_eq hD⟩

theorem zorn_twelve_label_singular_three_opposing_ranks
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (W : Submodule F (Vec 8 F))
    (hW : finrank F W = 3) (hWN : TotallySingular W)
    (hL : (subspaceSupport d.a W).card = 12) :
    let L := subspaceSupport d.a W
    (finrank F (labelSpan (F := F) d.b L) = 7 ∧ finrank F (labelSpan (F := F) d.c L) = 7) ∨
    (finrank F (labelSpan (F := F) d.b L) = 7 ∧ finrank F (labelSpan (F := F) d.c L) = 8) ∨
    (finrank F (labelSpan (F := F) d.b L) = 8 ∧ finrank F (labelSpan (F := F) d.c L) = 7) := by
  dsimp only
  let L := subspaceSupport d.a W
  have h := zorn_twelve_label_singular_three_one_opposing_rank_at_most_seven d W hW hWN hL
  obtain ⟨_,hb,hc⟩ := zorn_eleven_labels_span_at_least_seven d L (by rw [hL]; decide)
  have hbU := Submodule.finrank_le (labelSpan (F := F) d.b L)
  have hcU := Submodule.finrank_le (labelSpan (F := F) d.c L)
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hbU hcU
  change finrank F (labelSpan (F := F) d.b L) ≤ 7 ∨ finrank F (labelSpan (F := F) d.c L) ≤ 7 at h
  change (finrank F (labelSpan (F := F) d.b L) = 7 ∧ finrank F (labelSpan (F := F) d.c L) = 7) ∨
    (finrank F (labelSpan (F := F) d.b L) = 7 ∧ finrank F (labelSpan (F := F) d.c L) = 8) ∨
    (finrank F (labelSpan (F := F) d.b L) = 8 ∧ finrank F (labelSpan (F := F) d.c L) = 7)
  omega

theorem zorn_singular_three_twelve_labels_give_opposite_four_or_six_support
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (W : Submodule F (Vec 8 F))
    (hW : finrank F W = 3) (hWN : TotallySingular W)
    (hL : (subspaceSupport d.a W).card = 12)
    (hFiveA : ∀ S : Finset (Fin 18), S.card = 5 → finrank F (labelSpan (F := F) d.a S) = 5)
    (hFiveB : ∀ S : Finset (Fin 18), S.card = 5 → finrank F (labelSpan (F := F) d.b S) = 5)
    (hFiveC : ∀ S : Finset (Fin 18), S.card = 5 → finrank F (labelSpan (F := F) d.c S) = 5) :
    let L := subspaceSupport d.a W
    (∃ y ∈ labelKernel d.b L, y ≠ 0 ∧ zornNorm y = 0 ∧
      ((activeVectorLabels d.b y).card = 4 ∨ (activeVectorLabels d.b y).card = 6)) ∨
    (∃ z ∈ labelKernel d.c L, z ≠ 0 ∧ zornNorm z = 0 ∧
      ((activeVectorLabels d.c z).card = 4 ∨ (activeVectorLabels d.c z).card = 6)) := by
  dsimp only
  let L := subspaceSupport d.a W
  obtain ⟨x,hx⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := F) (M := W)).mp (by omega)
  have hxN : x.1 ≠ 0 := fun h => hx (Subtype.ext h)
  have hSub : activeLabels d x.1 ⊆ L := fun i hi =>
    (mem_subspaceSupport _ _ _).mpr ⟨x.1,x.2,(mem_activeLabels _ _ _).mp hi⟩
  have hSmall (v : Fin 18 → Vec 8 F) (u : Vec 8 F) (hu : u ∈ labelKernel v L) :
      (activeVectorLabels v u).card ≤ 6 := by
    have h : activeVectorLabels v u ⊆ Finset.univ \ L := fun i hi =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun hj =>
        (mem_activeVectorLabels _ _ _).mp hi ((mem_labelKernel _ _ _).mp hu i hj)⟩
    have he := Finset.card_le_card h
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin] at he
    change L.card = 12 at hL
    omega
  have hSelect (v : Fin 18 → Vec 8 F) (hv : finrank F (labelSpan (F := F) v L) ≤ 7) :
      ∃ y ∈ labelKernel v L, y ≠ 0 := by
    have hDim := labelKernel_finrank v L
    obtain ⟨y,hy⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := F) (M := labelKernel v L)).mp (by omega)
    exact ⟨y.1,y.2,fun he => hy (Subtype.ext he)⟩
  rcases zorn_twelve_label_singular_three_one_opposing_rank_at_most_seven d W hW hWN hL with hb | hc
  · left
    obtain ⟨y,hy,hyN⟩ := hSelect d.b hb
    have hy0 := active_second_kernel_totallySingular d hxN y ((mem_labelKernel _ _ _).mpr (fun i hi =>
      (mem_labelKernel _ _ _).mp hy i (hSub hi)))
    let e := d.toZornTrilinear.swapFirstSecond.toCoordinate
    have h4 := zorn_nonzero_first_active_card_lower e (zornConjugate_ne_zero hyN)
    rw [zorn_swapFirstSecond_active] at h4
    have h5 := zorn_second_null_five_active_impossible_of_five_wise d hFiveA hFiveC y hyN hy0
    have h6 := hSmall d.b y hy
    exact ⟨y,hy,hyN,hy0,by omega⟩
  · right
    obtain ⟨z,hz,hzN⟩ := hSelect d.c hc
    have hz0 := active_output_kernel_totallySingular d hxN z ((mem_labelKernel _ _ _).mpr (fun i hi =>
      (mem_labelKernel _ _ _).mp hz i (hSub hi)))
    let D := d.toZornTrilinear.swapSecondThird.toCoordinate
    let t := polarDualCoordinates z
    have ht : t ≠ 0 := fun he => hzN ((Function.LeftInverse.injective polarDualCoordinates_involutive)
      (he.trans (polarDualCoordinatesLinear (F := F)).map_zero.symm))
    have ht0 : zornNorm t = 0 := (zornNorm_polarDualCoordinates z).trans hz0
    have hEq : activeVectorLabels D.b t = activeVectorLabels d.c z := (zorn_output_coordinate_supports d 0 z).2
    obtain ⟨hDA,_,hDC⟩ := zorn_coordinate_output_swap_preserves_five_wise d hFiveA hFiveB hFiveC
    have h5 := zorn_second_null_five_active_impossible_of_five_wise D hDA hDC t ht ht0
    have h4 := zorn_nonzero_first_active_card_lower D.toZornTrilinear.swapFirstSecond.toCoordinate
      (zornConjugate_ne_zero ht)
    rw [zorn_swapFirstSecond_active,hEq] at h4
    rw [hEq] at h5
    have h6 := hSmall d.c z hz
    exact ⟨z,hz,hzN,hz0,by omega⟩

end OctonionRank
