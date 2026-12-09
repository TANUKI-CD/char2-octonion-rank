import OctonionRank.LowerBound.GaleCompletionFrames
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace OctonionRank

open Matrix

variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]

private theorem matrix_of_frame_mul_inverse
    {κ ν : Type*} [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
    (v : (κ → F) ≃ₗ[F] (ν → F)) :
    LinearMap.toMatrix' v.toLinearMap * LinearMap.toMatrix' v.symm.toLinearMap = 1 := by
  rw [← LinearMap.toMatrix'_comp]
  have hv : v.toLinearMap.comp v.symm.toLinearMap = LinearMap.id := by
    apply LinearMap.ext
    exact v.apply_symm_apply
  rw [hv,LinearMap.toMatrix'_id]

theorem gale_twelve_term_completion_matrices
    (B : Matrix ι (Fin 8) F) (C : Matrix (Fin 8) ι F)
    (hB : Function.Injective B.mulVecLin) (hC : Function.Surjective C.mulVecLin)
    (hT : Fintype.card ι = 12) :
    ∃ (E : Matrix (Fin 8 ⊕ Fin 4) ι F) (E' : Matrix ι (Fin 8 ⊕ Fin 4) F)
      (A : Matrix ι (Fin 8 ⊕ Fin 4) F) (A' : Matrix (Fin 8 ⊕ Fin 4) ι F),
      E*E' = 1 ∧ E'*E = 1 ∧ A*A' = 1 ∧ A'*A = 1 ∧
        (∀ i j, E (Sum.inl i) j = C i j) ∧ (∀ i j, A i (Sum.inl j) = B i j) := by
  have hT' : Module.finrank F (ι → F) = 12 := (Module.finrank_fintype_fun_eq_card F).trans hT
  obtain ⟨e,f,he,hf⟩ := gale_twelve_term_completion_frames B.mulVecLin C.mulVecLin hB hC hT'
  let s := LinearEquiv.sumArrowLequivProdArrow (Fin 8) (Fin 4) F F
  let a := s.trans e
  let o := s.trans f
  let E := LinearMap.toMatrix' o.symm.toLinearMap
  let E' := LinearMap.toMatrix' o.toLinearMap
  let A := LinearMap.toMatrix' a.toLinearMap
  let A' := LinearMap.toMatrix' a.symm.toLinearMap
  refine ⟨E,E',A,A',matrix_of_frame_mul_inverse o.symm,matrix_of_frame_mul_inverse o,
    matrix_of_frame_mul_inverse a,matrix_of_frame_mul_inverse a.symm,?_,?_⟩
  · intro i j
    let w : ι → F := Pi.single j 1
    let u := s (o.symm w)
    have hU : f u = w := o.apply_symm_apply w
    have hOut := hf u.1 u.2
    change C.mulVecLin (f u) = u.1 at hOut
    rw [hU] at hOut
    change o.symm w (Sum.inl i) = C i j
    calc
      o.symm w (Sum.inl i) = u.1 i := rfl
      _ = C.mulVecLin w i := congrFun hOut.symm i
      _ = C i j := congrFun (Matrix.mulVec_single_one C j) i
  · intro i j
    have hIn : s (Pi.single (Sum.inl j) 1) = ((Pi.single j 1 : Vec 8 F), (0 : Vec 4 F)) := by
      apply Prod.ext
      · funext k
        simp [s, Pi.single_apply]
      · funext k
        simp [s]
    change e (s (Pi.single (Sum.inl j) 1)) i = B i j
    rw [hIn,he]
    exact congrFun (Matrix.mulVec_single_one B j) i

end OctonionRank
