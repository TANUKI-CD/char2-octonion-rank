import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace OctonionRank

open Module

variable {F M I J : Type*} [Field F] [AddCommGroup M] [Module F M]
variable [Fintype J]

def coefficientwiseMatrixMap (A : Matrix I J F) : (J → M) →ₗ[F] (I → M) :=
  LinearMap.pi (fun i => ∑ j, A i j • LinearMap.proj j)

theorem coefficientwise_matrix_map_apply (A : Matrix I J F) (p : J → M) (i : I) :
    coefficientwiseMatrixMap A p i = ∑ j, A i j • p j := by
  simp [coefficientwiseMatrixMap,LinearMap.sum_apply]

theorem coefficientwise_matrix_map_coordinate {D : Type*}
    (e : M →ₗ[F] (D → F)) (C : Matrix I J F) (p : J → M) (i : I) (k : D) :
    e (coefficientwiseMatrixMap C p i) k = C.mulVec (fun j => e (p j) k) i := by
  rw [coefficientwise_matrix_map_apply,map_sum,Finset.sum_apply]
  simp only [map_smul,Pi.smul_apply,smul_eq_mul,Matrix.mulVec,dotProduct]

variable [Module.Finite F M] [DecidableEq J]

omit [DecidableEq J] in
theorem coefficientwise_matrix_map_injective (A : Matrix I J F)
    (hA : Function.Injective A.mulVecLin) :
    Function.Injective (coefficientwiseMatrixMap (M := M) A) := by
  let e := (Module.finBasis F M).equivFun
  intro p q hpq
  funext j
  apply e.injective
  funext k
  have he : (fun j => e (p j) k) = fun j => e (q j) k := hA (by
    funext i
    have hi := congrArg (fun u : I → M => e.toLinearMap (u i) k) hpq
    change e.toLinearMap (coefficientwiseMatrixMap A p i) k =
      e.toLinearMap (coefficientwiseMatrixMap A q i) k at hi
    simpa only [coefficientwise_matrix_map_coordinate,Matrix.mulVecLin_apply,LinearEquiv.coe_coe] using hi)
  exact congrFun he j

noncomputable def coefficientwiseMatrixKernelEquiv (A : Matrix I J F) :
    (coefficientwiseMatrixMap (M := M) A).ker ≃ₗ[F] (Fin (finrank F M) → A.mulVecLin.ker) := by
  let e := (Module.finBasis F M).equivFun
  have h (v : J → M) (i : I) (k : Fin (finrank F M)) :
      e (coefficientwiseMatrixMap A v i) k = A.mulVec (fun j => e (v j) k) i := by
    rw [coefficientwise_matrix_map_apply,map_sum,Finset.sum_apply]
    simp only [map_smul,Pi.smul_apply,smul_eq_mul,Matrix.mulVec,dotProduct]
  let f : (coefficientwiseMatrixMap (M := M) A).ker →ₗ[F] (Fin (finrank F M) → A.mulVecLin.ker) := {
    toFun p k := ⟨fun j => e (p.1 j) k,by
      apply LinearMap.mem_ker.mpr
      funext i
      change A.mulVec (fun j => e (p.1 j) k) i = 0
      rw [← h]
      have hp : coefficientwiseMatrixMap A p.1 = 0 := p.2
      rw [congrFun hp i]
      change e (0 : M) k = 0
      rw [map_zero]
      rfl⟩
    map_add' p q := by
      funext k
      apply Subtype.ext
      funext j
      exact congrFun (e.map_add (p.1 j) (q.1 j)) k
    map_smul' s p := by
      funext k
      apply Subtype.ext
      funext j
      exact congrFun (e.map_smul s (p.1 j)) k }
  refine LinearEquiv.ofBijective f ⟨?_,?_⟩
  · intro p q hpq
    apply Subtype.ext
    funext j
    apply e.injective
    funext k
    exact congrFun (congrArg (fun v : A.mulVecLin.ker => v.1) (congrFun hpq k)) j
  · intro q
    let p (j : J) := e.symm (fun k => (q k).1 j)
    have hEq (j : J) : e (p j) = (fun k => (q k).1 j) := e.apply_symm_apply _
    have hp : p ∈ (coefficientwiseMatrixMap (M := M) A).ker := by
      apply LinearMap.mem_ker.mpr
      funext i
      apply e.injective
      funext k
      rw [h]
      change A.mulVec (fun j => e (p j) k) i = e (0 : M) k
      rw [map_zero]
      simp only [hEq]
      exact congrFun (q k).2 i
    refine ⟨⟨p,hp⟩,?_⟩
    funext k
    apply Subtype.ext
    funext j
    exact congrFun (hEq j) k

omit [DecidableEq J] in
theorem finrank_coefficientwise_matrix_kernel (A : Matrix I J F) :
    finrank F (coefficientwiseMatrixMap (M := M) A).ker =
      finrank F A.mulVecLin.ker * finrank F M := by
  rw [(coefficientwiseMatrixKernelEquiv (M := M) A).finrank_eq,Module.finrank_pi_fintype]
  simp [mul_comm]

omit [DecidableEq J] in
theorem coefficientwise_matrix_range_eq_kernel {K : Type*} [Fintype K]
    (A : Matrix J K F) (B : Matrix I J F) (h : A.mulVecLin.range = B.mulVecLin.ker) :
    (coefficientwiseMatrixMap (M := M) A).range = (coefficientwiseMatrixMap (M := M) B).ker := by
  classical
  let e := (Module.finBasis F M).equivFun
  ext p
  constructor
  · rintro ⟨q,rfl⟩
    apply LinearMap.mem_ker.mpr
    funext i
    apply e.injective
    funext k
    change e.toLinearMap (coefficientwiseMatrixMap B (coefficientwiseMatrixMap A q) i) k =
      e.toLinearMap (0 : M) k
    rw [coefficientwise_matrix_map_coordinate]
    simp_rw [coefficientwise_matrix_map_coordinate]
    have he : A.mulVec (fun j => e (q j) k) ∈ B.mulVecLin.ker := h ▸ LinearMap.mem_range_self A.mulVecLin _
    have hz : B.mulVec (A.mulVec (fun j => e (q j) k)) = 0 := he
    rw [map_zero]
    exact congrFun hz i
  · intro hp
    have hPreimage (k : Fin (finrank F M)) : ∃ q : K → F, A.mulVec q = fun j => e (p j) k := by
      have he : (fun j => e (p j) k) ∈ B.mulVecLin.ker := by
        apply LinearMap.mem_ker.mpr
        funext i
        change B.mulVec (fun j => e (p j) k) i = 0
        change B.mulVec (fun j => e.toLinearMap (p j) k) i = 0
        rw [← coefficientwise_matrix_map_coordinate]
        have hzero := congrFun (LinearMap.mem_ker.mp hp) i
        change coefficientwiseMatrixMap B p i = 0 at hzero
        rw [hzero,map_zero]
        rfl
      rw [← h] at he
      exact he
    choose q hq using hPreimage
    let r (j : K) := e.symm (fun k => q k j)
    refine ⟨r,?_⟩
    funext i
    apply e.injective
    funext k
    change e.toLinearMap (coefficientwiseMatrixMap A r i) k = e (p i) k
    rw [coefficientwise_matrix_map_coordinate]
    have hr (j : K) : e (r j) k = q k j := congrFun (e.apply_symm_apply _) k
    change A.mulVec (fun j => e (r j) k) i = e (p i) k
    simp_rw [hr]
    exact congrFun (hq k) i

end OctonionRank
