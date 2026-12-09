import OctonionRank.LowerBound.HyperbolicFrames
import OctonionRank.LowerBound.ModeSymmetry
import OctonionRank.LowerBound.QuaternionRestriction

namespace OctonionRank

variable {F : Type*} [Field F] {n : ℕ}

theorem zorn_restriction_rank_le_of_reflection
    (W V : Matrix (Fin 8) (Fin n) F) (a : Vec 8 F) (ha : zornNorm a ≠ 0)
    (h : ∀ x, V.mulVec x = zornReflection a (W.mulVec x)) :
    tensorRank (restrictTensor zornTensor W) ≤ tensorRank (restrictTensor zornTensor V) := by
  let U := LinearMap.toMatrix' (zornConjugateLinear.comp W.mulVecLin)
  have hU (x : Vec n F) : U.mulVec x = zornConjugate (W.mulVec x) := by
    change (LinearMap.toMatrix' (zornConjugateLinear.comp W.mulVecLin)).mulVec x = _
    rw [LinearMap.toMatrix'_mulVec]
    rfl
  have hV (x : Vec n F) : V.mulVec x = (zornNormalizedMoufang a ha).first (U.mulVec x) := by
    rw [h, hU, zornReflection_first _ _ ha]
  exact (zorn_restriction_rank_le_of_conjugate W U hU).trans
    (zorn_restriction_rank_le_of_autotopy U V (zornNormalizedMoufang a ha) hV)

theorem zorn_restriction_rank_le_of_reflectionProduct
    (l : List (Vec 8 F)) (hN : ∀ a ∈ l, zornNorm a ≠ 0)
    (W V : Matrix (Fin 8) (Fin n) F)
    (h : ∀ x, V.mulVec x = zornReflectionProduct l (W.mulVec x)) :
    tensorRank (restrictTensor zornTensor W) ≤ tensorRank (restrictTensor zornTensor V) := by
  induction l generalizing W V with
  | nil =>
      have hEq : V = W := by
        apply Matrix.ext_of_mulVec_single
        intro j
        exact h (Pi.single j 1)
      rw [hEq]
  | cons a l ih =>
      let A := LinearMap.toMatrix' ((zornReflectionLinear a).comp W.mulVecLin)
      have hA (x : Vec n F) : A.mulVec x = zornReflection a (W.mulVec x) := by
        change (LinearMap.toMatrix' ((zornReflectionLinear a).comp W.mulVecLin)).mulVec x = _
        rw [LinearMap.toMatrix'_mulVec]
        exact zornReflectionLinear_apply a _
      have hRest (x : Vec n F) : V.mulVec x = zornReflectionProduct l (A.mulVec x) := by
        rw [hA]
        exact h x
      exact (zorn_restriction_rank_le_of_reflection W A a (hN a (by simp)) hA).trans
        (ih (fun b hb => hN b (by simp [hb])) A V hRest)

end OctonionRank
