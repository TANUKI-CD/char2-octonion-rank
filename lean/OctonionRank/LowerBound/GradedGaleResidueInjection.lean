import OctonionRank.LowerBound.HomogeneousResidueSpaces
import OctonionRank.LowerBound.CoefficientwiseMatrixKernels
import OctonionRank.LowerBound.GaleGroupRankBounds

namespace OctonionRank

open Module MvPolynomial
open scoped Classical

variable {F ι κ τ : Type*} [Field F]
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

noncomputable def homogeneousDivisibilitySubspace
    (n : ℕ) (g : ι → κ) (ell : κ → homogeneousSubmodule (Fin 3) F 1) :
    Submodule F (ι → homogeneousSubmodule (Fin 3) F (n+1)) :=
  Submodule.pi Set.univ (fun i => (homogeneousLinearMultiplication (ell (g i)) n).range)

/-- A finite family of linear maps cuts down a finite-dimensional space by at most the sum of
their ranks. -/
theorem finrank_le_finrank_iInf_ker_add_sum {U : Type*} [AddCommGroup U] [Module F U]
    [FiniteDimensional F U] {W : κ → Type*} [hW : ∀ j, AddCommGroup (W j)] [hM : ∀ j, Module F (W j)]
    (f : ∀ j, U →ₗ[F] W j) (s : Finset κ) :
    finrank F U ≤ finrank F (⨅ j ∈ s, (f j).ker : Submodule F U) +
      ∑ j ∈ s, finrank F (f j).range := by
  induction s using Finset.induction_on with
  | empty =>
    have h : (⨅ j ∈ (∅ : Finset κ), (f j).ker : Submodule F U) = ⊤ := by simp
    rw [h,finrank_top]
    simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hInf : (⨅ j ∈ insert a s, (f j).ker : Submodule F U) =
        (f a).ker ⊓ ⨅ j ∈ s, (f j).ker := by
      rw [Finset.iInf_insert]
    rw [hInf]
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (f a).ker (⨅ j ∈ s, (f j).ker)
    have h2 := Submodule.finrank_le ((f a).ker ⊔ ⨅ j ∈ s, (f j).ker)
    have h3 := LinearMap.finrank_range_add_finrank_ker (f a)
    omega

set_option maxHeartbeats 400000 in
theorem graded_gale_residue_dimension_bound
    (n : ℕ) (g : ι → κ) (ell : κ → homogeneousSubmodule (Fin 3) F 1)
    (G : Matrix τ ι F)
    (U : Submodule F (ι → homogeneousSubmodule (Fin 3) F (n+1)))
    (hPrime : ∀ j, Prime (ell j).1)
    (hDistinct : ∀ i j, i ≠ j → ¬ (ell i).1 ∣ (ell j).1)
    (hClear : ∀ u ∈ U, ∀ t : τ,
      (∑ j : κ, (∏ i ∈ Finset.univ.erase j, (ell i).1) *
        ((∑ i : labelGroup g j, G t i.1 • u i.1) : homogeneousSubmodule (Fin 3) F (n+1)).1) = 0) :
    finrank F U ≤ finrank F ((homogeneousDivisibilitySubspace n g ell).comap U.subtype) +
      ∑ j : κ, finrank F (Matrix.submatrix G id (fun i : labelGroup g j => i.1)).mulVecLin.ker * (n+2) := by
  classical
  have hHN : Module.Finite F (homogeneousSubmodule (Fin 3) F (n+1)) :=
    Module.Finite.of_fg (homogeneousSubmodule_fg (Fin 3) F (n+1))
  have hFU : FiniteDimensional F U := FiniteDimensional.finiteDimensional_submodule _
  let f (j : κ) : U →ₗ[F] (labelGroup g j →
      (homogeneousSubmodule (Fin 3) F (n+1) ⧸ (homogeneousLinearMultiplication (ell j) n).range)) :=
    LinearMap.pi (fun i => ((homogeneousLinearMultiplication (ell j) n).range.mkQ).comp
      ((LinearMap.proj i.1).comp U.subtype))
  have hRange (j : κ) : (f j).range ≤ (coefficientwiseMatrixMap
      (M := homogeneousSubmodule (Fin 3) F (n+1) ⧸ (homogeneousLinearMultiplication (ell j) n).range)
      (Matrix.submatrix G id (fun i : labelGroup g j => i.1))).ker := by
    rintro _ ⟨u,rfl⟩
    apply LinearMap.mem_ker.mpr
    funext t
    rw [coefficientwise_matrix_map_apply]
    have hPoly := cleared_group_poles_force_local_divisibility (fun i => (ell i).1)
      (fun i => ((∑ k : labelGroup g i, G t k.1 • u.1 k.1) :
        homogeneousSubmodule (Fin 3) F (n+1)).1) hPrime hDistinct (hClear u.1 u.2 t) j
    have he : (∑ i : labelGroup g j, G t i.1 • u.1 i.1) ∈
        (homogeneousLinearMultiplication (ell j) n).range :=
      (homogeneous_linear_multiple_mem_range_iff_dvd (ell j) (hPrime j).ne_zero n _).mpr hPoly
    have hZero : (homogeneousLinearMultiplication (ell j) n).range.mkQ
        (∑ i : labelGroup g j, G t i.1 • u.1 i.1) = 0 := by
      rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
      exact he
    rw [map_sum] at hZero
    simp only [map_smul] at hZero
    simpa [f] using hZero
  have hKer : (⨅ j ∈ (Finset.univ : Finset κ), (f j).ker : Submodule F U) =
      (homogeneousDivisibilitySubspace n g ell).comap U.subtype := by
    ext u
    simp only [Submodule.mem_iInf,Finset.mem_univ,forall_true_left,Submodule.mem_comap,
      Submodule.coe_subtype]
    constructor
    · intro hu
      apply Submodule.mem_pi.mpr
      intro i _
      have hi : i ∈ labelGroup g (g i) := by simp [labelGroup]
      have hv := congrFun (LinearMap.mem_ker.mp (hu (g i))) ⟨i,hi⟩
      have hv' : (homogeneousLinearMultiplication (ell (g i)) n).range.mkQ (u.1 i) = 0 := hv
      rwa [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at hv'
    · intro hu j
      apply LinearMap.mem_ker.mpr
      funext i
      have hi : g i.1 = j := (Finset.mem_filter.mp i.2).2
      have h : u.1 i.1 ∈ (homogeneousLinearMultiplication (ell (g i.1)) n).range :=
        (Submodule.mem_pi.mp hu) i.1 (Set.mem_univ _)
      rw [hi] at h
      change (homogeneousLinearMultiplication (ell j) n).range.mkQ (u.1 i.1) = 0
      rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
      exact h
  have hMain := finrank_le_finrank_iInf_ker_add_sum (F := F) (U := ↥U) (W := fun j => (labelGroup g j →
      (homogeneousSubmodule (Fin 3) F (n+1) ⧸ (homogeneousLinearMultiplication (ell j) n).range)))
    (hW := fun j => inferInstance) (hM := fun j => inferInstance) f Finset.univ
  rw [hKer] at hMain
  refine hMain.trans (Nat.add_le_add_left (Finset.sum_le_sum (fun j _ => ?_)) _)
  have hQ : Module.Finite F (homogeneousSubmodule (Fin 3) F (n+1) ⧸
      (homogeneousLinearMultiplication (ell j) n).range) := inferInstance
  refine (Submodule.finrank_mono (hRange j)).trans (le_of_eq ?_)
  rw [finrank_coefficientwise_matrix_kernel,
    ternary_linear_residue_degree_dimension (ell j) (hPrime j).ne_zero n]

noncomputable def groupedHomogeneousMultiplication
    (n : ℕ) (g : ι → κ) (ell : κ → homogeneousSubmodule (Fin 3) F 1) :
    (ι → homogeneousSubmodule (Fin 3) F n) →ₗ[F] (ι → homogeneousSubmodule (Fin 3) F (n+1)) :=
  LinearMap.pi (fun i => (homogeneousLinearMultiplication (ell (g i)) n).comp (LinearMap.proj i))

set_option maxHeartbeats 1300000 in
theorem graded_gale_divisibility_kernel_at_most_slice_kernel
    {β γ : Type*} [Fintype β] [DecidableEq β]
    (n : ℕ) (g : ι → κ) (ell : κ → homogeneousSubmodule (Fin 3) F 1)
    (B : Matrix ι β F) (C : Matrix γ ι F) (G : Matrix τ ι F)
    (hExact : B.mulVecLin.range = G.mulVecLin.ker)
    (U : Submodule F (ι → homogeneousSubmodule (Fin 3) F (n+1)))
    (hOutput : U ≤ (coefficientwiseMatrixMap C).ker)
    (hEll : ∀ j, (ell j).1 ≠ 0)
    (hClear : ∀ u ∈ U, ∀ t : τ,
      (∑ j : κ, (∏ i ∈ Finset.univ.erase j, (ell i).1) *
        ((∑ i : labelGroup g j, G t i.1 • u i.1) : homogeneousSubmodule (Fin 3) F (n+1)).1) = 0) :
    let D := groupedHomogeneousMultiplication n g ell
    let L := (coefficientwiseMatrixMap C).comp (D.comp (coefficientwiseMatrixMap B))
    finrank F ((homogeneousDivisibilitySubspace n g ell).comap U.subtype) ≤ finrank F L.ker := by
  classical
  dsimp only
  let H := homogeneousSubmodule (Fin 3) F n
  let H' := homogeneousSubmodule (Fin 3) F (n+1)
  have hH : Module.Finite F H := Module.Finite.of_fg (homogeneousSubmodule_fg (Fin 3) F n)
  have hH' : Module.Finite F H' := Module.Finite.of_fg (homogeneousSubmodule_fg (Fin 3) F (n+1))
  let D := groupedHomogeneousMultiplication n g ell
  let B' := coefficientwiseMatrixMap (M := H) B
  let C' := coefficientwiseMatrixMap (M := H') C
  let G' := coefficientwiseMatrixMap (M := H) G
  let K := (C'.comp (D.comp B')).ker
  let V := (homogeneousDivisibilitySubspace n g ell).comap U.subtype
  have hSub : V.map U.subtype ≤ K.map (D.comp B') := by
    rintro _ ⟨u,hu,rfl⟩
    have hEach : ∀ i : ι, ∃ q : H, (homogeneousLinearMultiplication (ell (g i)) n) q = u.1 i := by
      intro i
      exact (Submodule.mem_pi.mp hu) i (Set.mem_univ _)
    choose q hq using hEach
    have hD : D q = u.1 := funext hq
    have hG : q ∈ G'.ker := by
      apply LinearMap.mem_ker.mpr
      funext t
      apply Subtype.ext
      have hc := hClear u.1 u.2 t
      let P : MvPolynomial (Fin 3) F := ∏ j : κ, (ell j).1
      have hp : P ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => hEll j)
      have hGroup (j : κ) :
          (∏ i ∈ Finset.univ.erase j, (ell i).1) *
            ((∑ i : labelGroup g j, G t i.1 • u.1 i.1) : H').1 =
            P * ∑ i : labelGroup g j, G t i.1 • (q i.1).1 := by
        simp only [Submodule.coe_sum,Submodule.coe_smul,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        have hi : g i.1 = j := (Finset.mem_filter.mp i.2).2
        have he := congrArg Subtype.val (hq i.1)
        change (ell (g i.1)).1 * (q i.1).1 = (u.1 i.1).1 at he
        rw [← he,hi,← mul_smul_comm,← mul_assoc,Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
      simp_rw [hGroup,← Finset.mul_sum] at hc
      have hSum : (∑ j : κ, ∑ i : labelGroup g j, G t i.1 • (q i.1).1) =
          ∑ i : ι, G t i • (q i).1 := by
        let z (i : ι) : MvPolynomial (Fin 3) F := G t i • (q i).1
        change (∑ j : κ, ∑ i : labelGroup g j, z i.1) = ∑ i : ι, z i
        simp only [labelGroup]
        rw [← Finset.sum_fiberwise_of_maps_to (fun i (_ : i ∈ (Finset.univ : Finset ι)) =>
          Finset.mem_univ (g i)) z]
        apply Finset.sum_congr rfl
        intro j _
        exact Finset.sum_coe_sort _ _
      rw [hSum] at hc
      rw [show G' q t = ∑ i, G t i • q i from coefficientwise_matrix_map_apply G q t]
      simp only [Submodule.coe_sum,Submodule.coe_smul,Submodule.coe_zero]
      exact (mul_eq_zero.mp hc).resolve_left hp
    have he : B'.range = G'.ker := coefficientwise_matrix_range_eq_kernel B G hExact
    rw [← he] at hG
    obtain ⟨r,hr⟩ := hG
    refine ⟨r,?_ ,?_⟩
    · change C' (D (B' r)) = 0
      rw [hr,hD]
      exact hOutput u.2
    · change D (B' r) = u.1
      rw [hr,hD]
  have h := (Submodule.finrank_mono hSub).trans (Submodule.finrank_map_le (D.comp B') K)
  rw [← (Submodule.equivMapOfInjective U.subtype Subtype.val_injective V).finrank_eq] at h
  exact h

end OctonionRank
