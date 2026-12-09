import OctonionRank.LowerBound.SingularTransport

namespace OctonionRank

open Module
open scoped BigOperators

variable {F : Type*} [Field F]

def canonicalSingularThree : Matrix (Fin 8) (Fin 3) F :=
  fun i j => if i.val = j.val then 1 else 0

theorem canonicalSingularThree_mulVec (x : Vec 3 F) :
    (canonicalSingularThree : Matrix (Fin 8) (Fin 3) F).mulVec x =
      ![x 0, x 1, x 2, 0, 0, 0, 0, 0] := by
  funext j
  fin_cases j <;> simp [canonicalSingularThree, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

def singularThreeScalarInput : Vec 3 F →ₗ[F] Vec 8 F where
  toFun p := ![p 0, 0, 0, 0, p 1, p 2, 0, 0]
  map_add' x y := by funext i; fin_cases i <;> simp
  map_smul' s x := by funext i; fin_cases i <;> simp

def singularThreeOtherInput : (Vec 3 F × F) →ₗ[F] Vec 8 F where
  toFun q := ![0, q.1 1, q.1 2, q.2, 0, 0, 0, q.1 0]
  map_add' x y := by funext i; fin_cases i <;> simp
  map_smul' s x := by funext i; fin_cases i <;> simp

def singularThreeVectorOutput : Vec 3 F →ₗ[F] Vec 8 F where
  toFun z := ![0, 0, 0, z 0, z 2, z 1, 0, 0]
  map_add' x y := by funext i; fin_cases i <;> simp
  map_smul' s x := by funext i; fin_cases i <;> simp

def singularThreeOutputIndex (ij : AlternatingPair 3) : Fin 8 :=
  if ij.1.1 = 0 then ij.1.2.castLE (by decide) else 6

theorem singularThree_scalar (x p : Vec 3 F) :
    zorn ((canonicalSingularThree : Matrix (Fin 8) (Fin 3) F).mulVec x)
      (singularThreeScalarInput p) = Pi.single 0 (dot x p) := by
  rw [canonicalSingularThree_mulVec]
  funext j
  fin_cases j <;> simp [singularThreeScalarInput, zorn, dot, Fin.sum_univ_succ]
  all_goals ring

variable [CharP F 2]

private theorem neg_eq_self_charTwo (a : F) : -a = a := by
  have hTwo : (2 : F) = 0 := CharP.cast_eq_zero F 2
  apply (eq_neg_of_add_eq_zero_left ?_).symm
  rw [← two_mul, hTwo, zero_mul]

theorem singularThree_vector (x : Vec 3 F) (p : Vec 3 F × F) (z : Vec 3 F) :
    dot (singularThreeVectorOutput z)
      (zorn ((canonicalSingularThree : Matrix (Fin 8) (Fin 3) F).mulVec x)
        (singularThreeOtherInput p)) = p.2 * dot x z := by
  rw [canonicalSingularThree_mulVec]
  simp [dot, singularThreeVectorOutput, singularThreeOtherInput, zorn,
    Fin.sum_univ_succ, sub_eq_add_neg, neg_eq_self_charTwo]
  ring

omit [CharP F 2] in
theorem singularThree_vector_scalar_zero (z : Vec 3 F) (a : F) :
    dot (singularThreeVectorOutput z) (Pi.single 0 a) = 0 := by
  simp [dot, singularThreeVectorOutput, Pi.single_apply]

theorem singularThree_exterior (x y : Vec 3 F) (s : F) (ij : AlternatingPair 3) :
    zorn ((canonicalSingularThree : Matrix (Fin 8) (Fin 3) F).mulVec x)
      (singularThreeOtherInput (y, s)) (singularThreeOutputIndex ij) =
        elementaryAlternating ij x y := by
  rw [canonicalSingularThree_mulVec]
  rcases ij with ⟨⟨i, j⟩, hij⟩
  fin_cases i <;> fin_cases j <;> simp [singularThreeOutputIndex] at hij ⊢
  all_goals simp [singularThreeOtherInput, zorn, elementaryAlternating, sub_eq_add_neg,
    neg_eq_self_charTwo]
  all_goals ring

omit [CharP F 2] in
theorem singularThreeOutputIndex_ne_zero (ij : AlternatingPair 3) :
    singularThreeOutputIndex ij ≠ 0 := by
  rcases ij with ⟨⟨i, j⟩, hij⟩
  fin_cases i <;> fin_cases j <;> simp [singularThreeOutputIndex] at hij ⊢

theorem canonicalSingularThree_length {r : ℕ}
    (d : Decomposition (restrictTensor (zornTensor : Tensor 8 8 8 F) canonicalSingularThree) r) :
    11 ≤ r := by
  classical
  let T := restrictTensor (zornTensor : Tensor 8 8 8 F) canonicalSingularThree
  let a (i : Fin r) := dotLinear (d.a i)
  let b (i : Fin r) := dotLinear (d.b i)
  let c (i : Fin r) := dotLinear (d.c i)
  have hDim : finrank F (Vec 3 F) = 3 := by simp [Module.finrank_fintype_fun_eq_card]
  have hCoordinate (p : Vec 3 F) (hp : p ≠ 0) : ∃ x, dot x p ≠ 0 := by
    obtain ⟨j, hj⟩ : ∃ j, p j ≠ 0 := by
      by_contra! hn
      exact hp (funext hn)
    exact ⟨Pi.single j 1, by simpa [dot, Pi.single_apply, ite_mul] using hj⟩
  have hSum (x : Vec 3 F) (y z : Vec 8 F) :
      dot z (eval T x y) = ∑ i, a i x * b i y * c i z := by
    rw [d.eval_eq]
    change (∑ o, z o * ∑ i, a i x * b i y * d.c i o) = _
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    change _ = a i x * b i y * ∑ o, d.c i o * z o
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro o _
    ring
  have hSep (p : Vec 3 F) (hp : p ≠ 0) : ∃ i, b i (singularThreeScalarInput p) ≠ 0 := by
    by_contra! hz
    obtain ⟨x, hx⟩ := hCoordinate p hp
    have he := hSum x (singularThreeScalarInput p) (Pi.single 0 1)
    rw [eval_restrictTensor, eval_zornTensor, singularThree_scalar] at he
    exact hx (by simpa [hz, dot, Pi.single_apply, ite_mul] using he)
  obtain ⟨S, hS, g, hg⟩ := block_substitution_graph b
    singularThreeScalarInput singularThreeOtherInput hDim hSep
  let G := singularThreeOtherInput - singularThreeScalarInput.comp g
  let A := Finset.univ \ S
  have hSurvivors (x : Vec 3 F) (y : Vec 3 F × F) (z : Vec 8 F) :
      dot z (eval T x (G y)) = ∑ i : A, a i.1 x * b i.1 (G y) * c i.1 z := by
    rw [hSum, Finset.sum_coe_sort A (fun i => a i x * b i (G y) * c i z)]
    symm
    apply Finset.sum_subset (Finset.subset_univ A)
    intro i _ hi
    have hiS : i ∈ S := by simpa [A] using hi
    have hz : b i (G y) = 0 := hg i hiS y
    simp [hz]
  have hGraph (x : Vec 3 F) (y : Vec 3 F × F) :
      eval T x (G y) =
        zorn (canonicalSingularThree.mulVec x) (singularThreeOtherInput y) -
          Pi.single 0 (dot x (g y)) := by
    rw [eval_restrictTensor, eval_zornTensor]
    change zorn (canonicalSingularThree.mulVec x) (singularThreeOtherInput y -
      singularThreeScalarInput (g y)) = _
    rw [sub_eq_add_neg, sub_eq_add_neg, ← neg_one_smul F (singularThreeScalarInput (g y)),
      zorn_add_right, zorn_smul_right, singularThree_scalar, neg_one_smul]
  have hSeparated (z : Vec 3 F) (hz : z ≠ 0) :
      ∃ i : A, c i.1 (singularThreeVectorOutput z) ≠ 0 := by
    by_contra! h
    obtain ⟨x, hx⟩ := hCoordinate z hz
    have he := hSurvivors x (0, 1) (singularThreeVectorOutput z)
    rw [hGraph] at he
    change dotLinear (singularThreeVectorOutput z) (_ - _) = _ at he
    rw [map_sub] at he
    change dot (singularThreeVectorOutput z) (_ : Vec 8 F) -
      dot (singularThreeVectorOutput z) (Pi.single 0 (dot x (g (0, 1)))) = _ at he
    rw [singularThree_vector, singularThree_vector_scalar_zero] at he
    exact hx (by simpa [h] using he)
  obtain ⟨B, hB, h, hh⟩ := block_substitution_graph (fun i : A => c i.1)
    singularThreeVectorOutput (LinearMap.id : Vec 8 F →ₗ[F] Vec 8 F) hDim hSeparated
  let H := LinearMap.id - singularThreeVectorOutput.comp h
  let b' (i : A) : Dual F (Vec 3 F) := (b i.1).comp (G.comp (LinearMap.inl F _ _))
  let C := (Finset.univ \ B).filter fun i => a i.1 ≠ 0 ∧ b' i ≠ 0
  have hExterior (x y : Vec 3 F) (ij : AlternatingPair 3) :
      dot (H (Pi.single (singularThreeOutputIndex ij) 1)) (eval T x (G (y, 0))) =
        elementaryAlternating ij x y := by
    let v : Vec 8 F := Pi.single (singularThreeOutputIndex ij) 1
    let e := eval T x (G (y, 0))
    have hDot (a b : Vec 8 F) : dot a b = dot b a := by
      simp only [dot, mul_comm]
    have hh' : dot (H v) e = dot v e - dot (singularThreeVectorOutput (h v)) e := by
      rw [hDot (H v) e, hDot v e, hDot (singularThreeVectorOutput (h v)) e]
      change dotLinear e (v - singularThreeVectorOutput (h v)) = _
      exact map_sub (dotLinear e) _ _
    have hZero : dot (singularThreeVectorOutput (h v)) e = 0 := by
      dsimp only [e]
      rw [hGraph]
      change dotLinear (singularThreeVectorOutput (h v)) (_ - _) = _
      rw [map_sub]
      change dot (singularThreeVectorOutput (h v)) (_ : Vec 8 F) -
        dot (singularThreeVectorOutput (h v)) (Pi.single 0 _) = _
      rw [singularThree_vector, singularThree_vector_scalar_zero]
      simp
    change dot (H v) e = _
    rw [hh', hZero, sub_zero]
    have he : dot v e = e (singularThreeOutputIndex ij) := by
      simp [dot, v, Pi.single_apply, ite_mul]
    rw [he]
    dsimp only [e]
    rw [hGraph]
    have hIndex := singularThreeOutputIndex_ne_zero ij
    simp only [Pi.sub_apply, Pi.single_eq_of_ne hIndex, sub_zero]
    exact singularThree_exterior x y 0 ij
  have hSpan (ij : AlternatingPair 3) :
      elementaryAlternating ij ∈ productSpan (fun i : C => a i.1.1) (fun i : C => b' i.1) := by
    let z := H (Pi.single (singularThreeOutputIndex ij) 1)
    have he : elementaryAlternating ij = ∑ i ∈ C, c i.1 z • bilinearProduct (a i.1) (b' i) := by
      apply LinearMap.ext
      intro x
      apply LinearMap.ext
      intro y
      change elementaryAlternating ij x y = bilinearEvaluation x y
        (∑ i ∈ C, c i.1 z • bilinearProduct (a i.1) (b' i))
      rw [map_sum, ← hExterior, hSurvivors]
      simp only [map_smul, smul_eq_mul, bilinearEvaluation_apply, bilinearProduct_apply]
      have hsum : ∑ i ∈ C, c i.1 z * (a i.1 x * b' i y) =
          ∑ i : A, c i.1 z * (a i.1 x * b' i y) := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro i _ hi
        by_cases hiB : i ∈ B
        · have hc : c i.1 z = 0 := hh i hiB (Pi.single (singularThreeOutputIndex ij) 1)
          simp [hc]
        · have hZero : a i.1 = 0 ∨ b' i = 0 := by
            by_cases ha : a i.1 = 0
            · exact Or.inl ha
            · exact Or.inr ((by simpa [C, hiB] using hi : a i.1 ≠ 0 → b' i = 0) ha)
          rcases hZero with hz | hz <;> simp [hz]
      rw [hsum]
      apply Finset.sum_congr rfl
      intro i _
      change a i.1 x * b' i y * c i.1 z = c i.1 z * (a i.1 x * b' i y)
      ring
    rw [he]
    let J := productSpan (fun i : C => a i.1.1) (fun i : C => b' i.1)
    apply J.sum_mem
    intro i hi
    exact J.smul_mem _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
  have hC := exterior_three_length (fun i : C => a i.1.1) (fun i : C => b' i.1)
    (fun i => (Finset.mem_filter.mp i.2).2.1) (fun i => (Finset.mem_filter.mp i.2).2.2) hSpan
  rw [Fintype.card_coe] at hC
  have hCard : C.card ≤ A.card - B.card := by
    have he := Finset.card_filter_le (Finset.univ \ B) (fun i => a i.1 ≠ 0 ∧ b' i ≠ 0)
    change C.card ≤ _ at he
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ, Fintype.card_coe] at he
    exact he
  have hA : A.card = r - S.card := by simp [A, Finset.card_sdiff]
  omega

theorem canonicalSingularThree_lower :
    11 ≤ tensorRank (restrictTensor (zornTensor : Tensor 8 8 8 F) canonicalSingularThree) := by
  obtain ⟨d⟩ := rank_hasDecomposition
    (restrictTensor (zornTensor : Tensor 8 8 8 F) canonicalSingularThree)
  exact canonicalSingularThree_length d

theorem zorn_singular_three_restriction_lower {n : ℕ}
    (V : Matrix (Fin 8) (Fin n) F) (hV : ∀ x, zornNorm (V.mulVec x) = 0)
    (hDim : finrank F (LinearMap.range V.mulVecLin) = 3) :
    11 ≤ tensorRank (restrictTensor zornTensor V) := by
  apply (canonicalSingularThree_lower (F := F)).trans
  refine zorn_singular_restriction_rank_le canonicalSingularThree V ?_ hV ?_
  · intro x
    rw [canonicalSingularThree_mulVec]
    simp [zornNorm]
  · rw [hDim]
    have hInj : Function.Injective (canonicalSingularThree : Matrix (Fin 8) (Fin 3) F).mulVecLin := by
      intro x y h
      change (canonicalSingularThree : Matrix (Fin 8) (Fin 3) F).mulVec x =
        canonicalSingularThree.mulVec y at h
      rw [canonicalSingularThree_mulVec, canonicalSingularThree_mulVec] at h
      funext i
      fin_cases i
      all_goals first
        | exact congrFun h 0
        | exact congrFun h 1
        | exact congrFun h 2
    rw [LinearMap.finrank_range_of_inj hInj]
    simp [Module.finrank_fintype_fun_eq_card]

end OctonionRank
