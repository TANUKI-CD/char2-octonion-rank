import OctonionRank.LowerBound.GaleOrthogonalCut

namespace OctonionRank

open Module
open scoped Classical

variable {F V X Z ι κ : Type*} [Field F]
variable [AddCommGroup V] [Module F V] [Module.Finite F V]
variable [AddCommGroup X] [Module F X] [Module.Finite F X]
variable [AddCommGroup Z] [Module F Z]

theorem finrank_finset_sup_le_sum [DecidableEq κ] (S : Finset κ) (W : κ → Submodule F V) :
    finrank F (S.sup W : Submodule F V) ≤ ∑ i ∈ S, finrank F (W i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i T hi hT =>
    rw [Finset.sup_insert,Finset.sum_insert hi]
    have hDim := Submodule.finrank_sup_add_finrank_inf_eq (W i) (T.sup W)
    omega

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

noncomputable def labelGroup (g : ι → κ) (j : κ) : Finset ι :=
  Finset.univ.filter (fun i => g i = j)

omit [Fintype ι] in
theorem term_embedding_injective (P : Finset ι) :
    Function.Injective (termEmbedding (F := F) P) := by
  intro x y he
  funext i
  have h := congrFun he i.1
  rwa [termEmbedding_apply,dite_eq_left i.2,termEmbedding_apply,dite_eq_left i.2] at h

theorem group_weighted_vector_in_sum_of_projected_spaces
    (N : Submodule F (ι → F)) (g : ι → κ) (w : ι → F) (hw : w ∈ N) (s : κ → F) :
    (fun i => s (g i) * w i) ∈
      Finset.univ.sup (fun j => (N.map (termProjection (F := F) (labelGroup g j))).map
        (termEmbedding (F := F) (labelGroup g j))) := by
  classical
  let U (j : κ) := (N.map (termProjection (F := F) (labelGroup g j))).map (termEmbedding (F := F) (labelGroup g j))
  let T := Finset.univ.sup U
  let x (j : κ) := termEmbedding (F := F) (labelGroup g j) (termProjection (F := F) (labelGroup g j) w)
  have hx (j : κ) : x j ∈ U j := ⟨_,⟨w,hw,rfl⟩,rfl⟩
  have hSum : (∑ j, s j • x j) = fun i => s (g i) * w i := by
    funext i
    rw [Finset.sum_apply,Finset.sum_eq_single (g i)]
    · change s (g i) * x (g i) i = _
      have h : i ∈ labelGroup g (g i) := by simp [labelGroup]
      rw [show x (g i) i = w i from by simp [x,termEmbedding_apply,h,termProjection]]
    · intro j _ h
      have he : i ∉ labelGroup g j := by simp [labelGroup,Ne.symm h]
      change s j * x j i = 0
      rw [show x j i = 0 from by simp [x,termEmbedding_apply,he],mul_zero]
    · simp
  change (fun i => s (g i) * w i) ∈ T
  rw [← hSum]
  exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ ((Finset.le_sup (f := U) (Finset.mem_univ j)) (hx j)))

omit [Module.Finite F X] in
theorem span_of_sliced_kernels_bounded_by_group_projection_ranks
    {P : Type*} (B : X →ₗ[F] (ι → F)) (C : (ι → F) →ₗ[F] Z) (hB : Function.Injective B)
    (g : ι → κ) (weights : P → κ → F) (hWeights : ∀ x j, weights x j ≠ 0)
    (L : P → X →ₗ[F] Z)
    (hFactor : ∀ x, L x = C.comp ((termDiagonal (fun i => weights x (g i))).comp B)) :
    finrank F (Submodule.span F {y : X | ∃ x, y ∈ (L x).ker}) ≤
      ∑ j : κ, finrank F (C.ker.map (termProjection (F := F) (labelGroup g j))) := by
  classical
  let U (j : κ) := (C.ker.map (termProjection (F := F) (labelGroup g j))).map (termEmbedding (F := F) (labelGroup g j))
  let W := Submodule.span F {y : X | ∃ x, y ∈ (L x).ker}
  have hSub : W.map B ≤ Finset.univ.sup U := by
    change (Submodule.span F _).map B ≤ _
    rw [Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨y,⟨x,hy⟩,rfl⟩
    let a := fun i => weights x (g i)
    let w := termDiagonal a (B y)
    have hw : w ∈ C.ker := by
      change C w = 0
      rw [hFactor] at hy
      exact hy
    have h := group_weighted_vector_in_sum_of_projected_spaces C.ker g w hw (fun j => (weights x j)⁻¹)
    have he : (fun i => (weights x (g i))⁻¹ * w i) = B y := by
      funext i
      change (weights x (g i))⁻¹ * (weights x (g i) * B y i) = B y i
      rw [inv_mul_cancel_left₀ (hWeights x (g i))]
    rwa [he] at h
  have h₁ := (Submodule.finrank_mono hSub).trans (finrank_finset_sup_le_sum Finset.univ U)
  rw [← (Submodule.equivMapOfInjective B hB W).finrank_eq] at h₁
  have hDim (j : κ) : finrank F (U j) = finrank F (C.ker.map (termProjection (F := F) (labelGroup g j))) :=
    (Submodule.equivMapOfInjective _ (term_embedding_injective _) _).finrank_eq.symm
  simpa only [hDim] using h₁

noncomputable def dualTermOutput (B : X →ₗ[F] (ι → F)) : (ι → F) →ₗ[F] Dual F X :=
  B.dualMap.comp (termCoordinateDual (F := F) (ι := ι)).toLinearMap

omit [Module.Finite F X] in
theorem projected_dual_term_output_kernel_dimension
    (B : X →ₗ[F] (ι → F)) (A : Finset ι) :
    finrank F ((dualTermOutput B).ker.map (termProjection (F := F) A)) =
      finrank F ((B.range.dualAnnihilator).map (termEmbedding (F := F) A).dualMap) := by
  classical
  let E := termCoordinateDual (F := F) (ι := ι)
  let E' := termCoordinateDual (F := F) (ι := A)
  let P := termProjection (F := F) A
  let J := termEmbedding (F := F) A
  have hEval (w : ι → F) : E' (P w) = J.dualMap (E w) := by
    apply (Pi.basisFun F A).ext
    intro i
    rw [Pi.basisFun_apply]
    change E' (P w) (Pi.single i 1) = E w (J (Pi.single i 1))
    rw [show J (Pi.single i 1) = Pi.single i.1 1 from termEmbedding_single A i]
    rw [show E' (P w) (Pi.single i 1) = P w i from term_coordinate_dual_at_single _ _,
      show E w (Pi.single i.1 1) = w i.1 from term_coordinate_dual_at_single _ _]
    rfl
  have hKer (w : ι → F) : w ∈ (dualTermOutput B).ker ↔ E w ∈ B.range.dualAnnihilator := by
    rw [← LinearMap.ker_dualMap_eq_dualAnnihilator_range]
    rfl
  have hMap : ((dualTermOutput B).ker.map P).map E'.toLinearMap = (B.range.dualAnnihilator).map J.dualMap := by
    ext u
    constructor
    · rintro ⟨_,⟨w,hw,rfl⟩,rfl⟩
      exact ⟨E w,(hKer w).mp hw,(hEval w).symm⟩
    · rintro ⟨f,hf,rfl⟩
      let w := E.symm f
      have h := hEval w
      change E' (P w) = J.dualMap (E (E.symm f)) at h
      rw [E.apply_symm_apply] at h
      have hW := (hKer w).mpr (show E (E.symm f) ∈ B.range.dualAnnihilator by rw [E.apply_symm_apply]; exact hf)
      exact ⟨P w,⟨w,hW,rfl⟩,h⟩
  rw [← hMap,E'.finrank_map_eq]

omit [Module.Finite F X] in
theorem grouped_gale_projection_ranks_sum_eq_label_count
    (B : X →ₗ[F] (ι → F)) (C : (ι → F) →ₗ[F] Z) (g : ι → κ)
    (hCut : ∀ j : κ,
      let A := labelGroup g j
      ∃ D : (A → F) ≃ₗ[F] (A → F),
        (B.range.comap (termEmbedding (F := F) A)).map D.toLinearMap =
          C.ker.map (termProjection (F := F) A)) :
    (∑ j : κ, finrank F (C.ker.map (termProjection (F := F) (labelGroup g j)))) +
      (∑ j : κ, finrank F ((dualTermOutput B).ker.map (termProjection (F := F) (labelGroup g j)))) =
        Fintype.card ι := by
  rw [← Finset.sum_add_distrib]
  have hDim (j : κ) :
      finrank F (C.ker.map (termProjection (F := F) (labelGroup g j))) +
        finrank F ((dualTermOutput B).ker.map (termProjection (F := F) (labelGroup g j))) =
          (labelGroup g j).card := by
    let A := labelGroup g j
    obtain ⟨D,hD⟩ := hCut j
    rw [projected_dual_term_output_kernel_dimension,← hD,D.finrank_map_eq,add_comm,
      gale_restricted_annihilator_dimension,Module.finrank_fintype_fun_eq_card,Fintype.card_coe]
  simp_rw [hDim,labelGroup]
  exact (Finset.card_eq_sum_card_fiberwise (f := g) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)).symm

noncomputable def dualTermInput (C : (ι → F) →ₗ[F] Z) : Dual F Z →ₗ[F] (ι → F) :=
  (termCoordinateDual (F := F) (ι := ι)).symm.toLinearMap.comp C.dualMap

theorem dual_term_input_injective (C : (ι → F) →ₗ[F] Z) (hC : Function.Surjective C) :
    Function.Injective (dualTermInput C) := by
  intro φ ψ h
  apply LinearMap.ext
  intro z
  obtain ⟨w,rfl⟩ := hC z
  have he := termCoordinateDual.symm.injective h
  exact LinearMap.congr_fun he w

theorem term_diagonal_self_adjoint (a : ι → F) (w v : ι → F) :
    termCoordinateDual (termDiagonal a w) v = termCoordinateDual w (termDiagonal a v) := by
  let e := termCoordinateDual (F := F) (ι := ι)
  have h : e (termDiagonal a w) = (e w).comp (termDiagonal a) := by
    apply (Pi.basisFun F ι).ext
    intro i
    rw [Pi.basisFun_apply]
    have he : termDiagonal a (Pi.single i 1) = a i • Pi.single i 1 := by
      funext j
      by_cases h : j = i
      · subst j
        simp [termDiagonal]
      · simp [termDiagonal,Pi.single_eq_of_ne h]
    change e (termDiagonal a w) (Pi.single i 1) = e w (termDiagonal a (Pi.single i 1))
    rw [he,map_smul,smul_eq_mul]
    rw [show e (termDiagonal a w) (Pi.single i 1) = termDiagonal a w i from term_coordinate_dual_at_single _ _,
      show e w (Pi.single i 1) = w i from term_coordinate_dual_at_single _ _]
    rfl
  exact LinearMap.congr_fun h v

omit [Module.Finite F X] in
theorem dual_weighted_slice_factorization (B : X →ₗ[F] (ι → F)) (C : (ι → F) →ₗ[F] Z) (a : ι → F) :
    (C.comp ((termDiagonal a).comp B)).dualMap =
      (dualTermOutput B).comp ((termDiagonal a).comp (dualTermInput C)) := by
  apply LinearMap.ext
  intro φ
  apply LinearMap.ext
  intro y
  let w := dualTermInput C φ
  have hEval : termCoordinateDual w = C.dualMap φ := termCoordinateDual.apply_symm_apply _
  change φ (C (termDiagonal a (B y))) = termCoordinateDual (termDiagonal a w) (B y)
  rw [term_diagonal_self_adjoint,hEval]
  rfl

omit [DecidableEq ι] [Fintype κ] in
theorem grouped_gale_projection_equality_of_simple_root_at_each_group
    (B : X →ₗ[F] (ι → F)) (C : (ι → F) →ₗ[F] Z) (hB : Function.Injective B) (g : ι → κ)
    (hSimple : ∀ j : κ, ∃ a b : ι → F,
      (∀ i, g i = j ↔ a i = 0) ∧ (∀ i, g i = j → b i ≠ 0) ∧
      (∀ x, C (termDiagonal a (B x)) = 0 →
        C (termDiagonal b (B x)) ∈ (C.comp ((termDiagonal a).comp B)).range) ∧
      finrank F (C.comp ((termDiagonal a).comp B)).ker = finrank F C.ker) :
    ∀ j : κ, let A := labelGroup g j
      ∃ D : (A → F) ≃ₗ[F] (A → F),
        (B.range.comap (termEmbedding (F := F) A)).map D.toLinearMap =
          C.ker.map (termProjection (F := F) A) := by
  intro j
  obtain ⟨a,b,ha,hb,hDerivative,hRank⟩ := hSimple j
  let A := labelGroup g j
  have hA (i : ι) : i ∈ A ↔ a i = 0 := by simpa [A,labelGroup] using ha i
  have hB' (i : ι) (hi : i ∈ A) : b i ≠ 0 := hb i (by simpa [A,labelGroup] using hi)
  obtain ⟨hPJ,hKer,hPD,hD⟩ := term_diagonal_root_data a b A hA hB'
  let D := termDiagonalEquiv (fun i : A => b i.1) (fun i => hB' i.1 i.2)
  exact ⟨D,gale_simple_root_image_eq B C (termDiagonal a) (termDiagonal b)
    (termEmbedding A) (termProjection A) D hB hPJ hKer hPD hD hDerivative hRank⟩

end OctonionRank
