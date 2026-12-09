import OctonionRank.LowerBound.GaleCoordinateCut
import OctonionRank.LowerBound.SmoothConicGaleRanks
import Mathlib.LinearAlgebra.Dual.Basis

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

noncomputable def termCoordinateDual {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (ι → F) ≃ₗ[F] Dual F (ι → F) :=
  (Pi.basisFun F ι).toDualEquiv

theorem term_coordinate_dual_at_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → F) (i : ι) : termCoordinateDual x (Pi.single i 1) = x i := by
  change (Pi.basisFun F ι).toDual x (Pi.single i 1) = x i
  rw [← Pi.basisFun_apply F ι i, Basis.toDual_apply_left, Pi.basisFun_repr]

theorem term_coordinate_dual_single {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    termCoordinateDual (F := F) (Pi.single i 1) = LinearMap.proj i := by
  apply (Pi.basisFun F ι).ext
  intro j
  rw [Pi.basisFun_apply,term_coordinate_dual_at_single, LinearMap.proj_apply]
  by_cases h : i = j
  · subst j
    simp
  · simp [h, Ne.symm h]

noncomputable def inputTermColumns
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (L : Finset (Fin 18)) :
    (L → F) →ₗ[F] Dual F (Vec 8 F) := by
  classical
  exact (conicTermInput d L).dualMap.comp termCoordinateDual.toLinearMap

theorem input_term_column_at_single
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (L : Finset (Fin 18)) (i : L) :
    inputTermColumns d L (Pi.single i 1) = dotLinear (d.b i.1) := by
  classical
  change (conicTermInput d L).dualMap (termCoordinateDual (Pi.single i 1)) = _
  rw [term_coordinate_dual_single]
  rfl

theorem output_term_column_at_single
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (L : Finset (Fin 18)) (i : L) :
    conicTermOutput d L (Pi.single i 1) = d.c i.1 := by
  classical
  rw [conicTermOutput_apply]
  simp [Pi.single_apply,ite_smul]

noncomputable def inputDependencyEquiv
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (L : Finset (Fin 18)) :
    (inputTermColumns d L).ker ≃ₗ[F] (conicTermInput d L).range.dualAnnihilator := by
  classical
  let B := conicTermInput d L
  let C := inputTermColumns d L
  let e : (L → F) ≃ₗ[F] Dual F (L → F) := termCoordinateDual
  have hm (x : L → F) : e x ∈ B.range.dualAnnihilator ↔ x ∈ C.ker := by
    rw [Submodule.mem_dualAnnihilator, LinearMap.mem_ker]
    constructor
    · intro h
      apply LinearMap.ext
      intro y
      exact h (B y) ⟨y,rfl⟩
    · intro h _ hy
      obtain ⟨y,rfl⟩ := hy
      exact LinearMap.congr_fun h y
  refine e.ofSubmodules C.ker B.range.dualAnnihilator ?_
  ext φ
  obtain ⟨x,rfl⟩ := e.surjective φ
  rw [Submodule.mem_map]
  refine ⟨?_,fun h => ⟨x,(hm x).mp h,rfl⟩⟩
  rintro ⟨y,hy,he⟩
  exact (hm x).mpr ((e.injective he) ▸ hy)

theorem input_dependency_equiv_evaluation
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (L : Finset (Fin 18))
    (x : (inputTermColumns d L).ker) (i : L) :
    conicInputGaleRow d L i (inputDependencyEquiv d L x) = x.1 i :=
  term_coordinate_dual_at_single x.1 i

theorem conic_input_gale_projected_pairs
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18)
    (L : Finset (Fin 18)) (hL : L.card = 12) (A : Finset L) (hA : A.card = 4)
    (hRank : finrank F (labelSpan (F := F) (fun i : L => dotLinear (d.b i.1))
      (Finset.univ \ A)) = 6)
    (hSix : ∀ D : Finset L, D ⊆ Finset.univ \ A → D.card = 6 →
      LinearIndependent F (fun i : D => dotLinear (d.b i.1.1)))
    (i j : L) (hi : i ∉ A) (hj : j ∉ A) (hij : i ≠ j) :
    let W := labelSpan (F := F) (conicInputGaleRow d L) A
    2 ≤ finrank F (labelSpan (F := F) (fun k => W.mkQ (conicInputGaleRow d L k)) {i,j}) := by
  let C := inputTermColumns d L
  have hc : Fintype.card L = 12 := by simpa using hL
  have hRank' : finrank F (labelSpan (F := F) (fun k => C (Pi.single k 1)) (Finset.univ \ A)) = 6 := by
    have he : (fun k : L => C (Pi.single k 1)) = fun k => dotLinear (d.b k.1) :=
      funext (input_term_column_at_single d L)
    rw [he]
    exact hRank
  have hSix' (D : Finset L) (hsub : D ⊆ Finset.univ \ A) (hcard : D.card = 6) :
      LinearIndependent F (fun k : D => C (Pi.single k.1 1)) := by
    have he : (fun k : D => C (Pi.single k.1 1)) = fun k => dotLinear (d.b k.1.1) :=
      funext (fun k => input_term_column_at_single d L k.1)
    rw [he]
    exact hSix D hsub hcard
  obtain ⟨hDim,hTest⟩ := gale_cut_of_six_independent_columns C hc A hA hRank' hSix' i j hi hj hij
  have res := gale_projected_pairs_transport (F := F) (V := Dual F (Vec 8 F))
    (ι := L) (K := (conicTermInput d L).range.dualAnnihilator)
    C A (conicInputGaleRow d L) (inputDependencyEquiv d L)
    (input_dependency_equiv_evaluation d L) i j hij hDim hTest
  exact res

theorem input_term_columns_surjective
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (L : Finset (Fin 18))
    (h : Function.Injective (conicTermInput d L)) :
    Function.Surjective (inputTermColumns d L) :=
  (LinearMap.dualMap_surjective_of_injective h).comp termCoordinateDual.surjective

theorem finrank_input_gale_rows_eq_coordinate_cut_rank
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) 18) (L : Finset (Fin 18)) (A : Finset L) :
    finrank F (labelSpan (F := F) (conicInputGaleRow d L) A) =
      finrank F (((termProjection (F := F) A).domRestrict (inputTermColumns d L).ker).range) := by
  let C := inputTermColumns d L
  let K := (conicTermInput d L).range.dualAnnihilator
  let : AddCommGroup K := @Submodule.addCommGroup F (Dual F (L → F)) _ (inferInstance) _ K
  let e := inputDependencyEquiv d L
  let f : K →ₗ[F] (A → F) := LinearMap.pi fun i => conicInputGaleRow d L i.1
  let g := (termProjection (F := F) A).domRestrict C.ker
  have hG : g = f.comp e.toLinearMap := by
    apply LinearMap.ext
    intro x
    funext i
    exact (input_dependency_equiv_evaluation d L x i.1).symm
  have hR : g.range = f.range := by rw [hG,LinearMap.range_comp_of_range_eq_top _ e.range]
  have hRows : Set.range (fun i : A => (LinearMap.proj i).comp f) = conicInputGaleRow d L '' (A : Set L) := by
    ext w
    exact ⟨fun ⟨i,hi⟩ => ⟨i.1,i.2,hi⟩,fun ⟨i,hi,hw⟩ => ⟨⟨i,hi⟩,hw⟩⟩
  have h := finrank_pi_rows_eq_finrank_range (F := F) (V := K) f
  rw [hRows,← hR] at h
  exact h

end OctonionRank
