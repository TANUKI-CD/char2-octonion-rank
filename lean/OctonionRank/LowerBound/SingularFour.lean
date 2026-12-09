import OctonionRank.LowerBound.ExteriorObstruction
import OctonionRank.LowerBound.SelectedEvaluations
import OctonionRank.Reductions.Restriction
import OctonionRank.Zorn
import Mathlib.Algebra.BigOperators.Fin

namespace OctonionRank

open Module
open scoped BigOperators

variable {F : Type*} [Field F]

def canonicalSingularFour : Matrix (Fin 8) (Fin 4) F :=
  fun i j => if i.val = j.val then 1 else 0

theorem canonicalSingularFour_mulVec (x : Vec 4 F) :
    (canonicalSingularFour : Matrix (Fin 8) (Fin 4) F).mulVec x =
      ![x 0, x 1, x 2, x 3, 0, 0, 0, 0] := by
  funext j
  fin_cases j <;> simp [canonicalSingularFour, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

def singularFourScalarInput : Vec 4 F →ₗ[F] Vec 8 F where
  toFun p := ![p 0, 0, 0, 0, p 1, p 2, p 3, 0]
  map_add' x y := by funext i; fin_cases i <;> simp
  map_smul' s x := by funext i; fin_cases i <;> simp

def singularFourExteriorInput : Vec 4 F →ₗ[F] Vec 8 F where
  toFun y := ![0, y 1, y 2, y 3, 0, 0, 0, y 0]
  map_add' x y := by funext i; fin_cases i <;> simp
  map_smul' s x := by funext i; fin_cases i <;> simp

def singularFourOutputIndex (ij : AlternatingPair 4) : Fin 8 :=
  if ij.1.1 = 0 then ij.1.2.castLE (by decide)
  else if ij.1.1 = 1 then (if ij.1.2 = 2 then 6 else 5) else 4

theorem singularFourOutputIndex_ne_zero (ij : AlternatingPair 4) : singularFourOutputIndex ij ≠ 0 := by
  rcases ij with ⟨⟨i, j⟩, hij⟩
  fin_cases i <;> fin_cases j <;> simp [singularFourOutputIndex] at hij ⊢

theorem singularFourScalar_pairing (x p : Vec 4 F) :
    zorn ((canonicalSingularFour : Matrix (Fin 8) (Fin 4) F).mulVec x)
      (singularFourScalarInput p) = Pi.single 0 (dot x p) := by
  rw [canonicalSingularFour_mulVec]
  funext j
  fin_cases j <;> simp [singularFourScalarInput, zorn, dot, Fin.sum_univ_succ]
  all_goals ring

theorem singularFourExterior_pairing [CharP F 2] (x y : Vec 4 F) (ij : AlternatingPair 4) :
    zorn ((canonicalSingularFour : Matrix (Fin 8) (Fin 4) F).mulVec x)
      (singularFourExteriorInput y) (singularFourOutputIndex ij) =
    elementaryAlternating ij x y := by
  have hNeg (a : F) : -a = a := by
    have hTwo : (2 : F) = 0 := CharP.cast_eq_zero F 2
    apply (eq_neg_of_add_eq_zero_left ?_).symm
    rw [← two_mul, hTwo, zero_mul]
  rw [canonicalSingularFour_mulVec]
  rcases ij with ⟨⟨i, j⟩, hij⟩
  fin_cases i <;> fin_cases j <;> simp [singularFourOutputIndex] at hij ⊢
  all_goals simp [singularFourExteriorInput, zorn, elementaryAlternating, sub_eq_add_neg, hNeg]
  all_goals ring

theorem canonicalSingularFour_length [CharP F 2] {r : ℕ}
    (d : Decomposition (restrictTensor (zornTensor : Tensor 8 8 8 F) canonicalSingularFour) r) :
    13 ≤ r := by
  classical
  let T := restrictTensor (zornTensor : Tensor 8 8 8 F) canonicalSingularFour
  let β (i : Fin r) := dotLinear (d.b i)
  let a (i : Fin r) := dotLinear (d.a i)
  have hSep (p : Vec 4 F) (hp : p ≠ 0) : ∃ i, β i (singularFourScalarInput p) ≠ 0 := by
    by_contra! h
    obtain ⟨j, hj⟩ : ∃ j, p j ≠ 0 := by
      by_contra! hz
      exact hp (funext hz)
    let x : Vec 4 F := Pi.single j 1
    have he := d.eval_eq x (singularFourScalarInput p)
    change eval T x (singularFourScalarInput p) = _ at he
    have he0 := congrFun he 0
    rw [show T = restrictTensor (zornTensor : Tensor 8 8 8 F) canonicalSingularFour from rfl,
      eval_restrictTensor, eval_zornTensor, singularFourScalar_pairing] at he0
    change (Pi.single 0 (dot x p) : Vec 8 F) 0 =
      ∑ i, dot (d.a i) x * β i (singularFourScalarInput p) * d.c i 0 at he0
    simp [h, x, dot, Pi.single_apply, ite_mul] at he0
    exact hj he0
  have hDim : finrank F (Vec 4 F) = 4 := by simp [Module.finrank_fintype_fun_eq_card]
  obtain ⟨S, hS, L, hKill⟩ := block_substitution_graph β
    singularFourScalarInput singularFourExteriorInput hDim hSep
  let G := singularFourExteriorInput - singularFourScalarInput.comp L
  let b (i : Fin r) := (β i).comp G
  have hG (x y : Vec 4 F) (ij : AlternatingPair 4) :
      elementaryAlternating ij x y = eval T x (G y) (singularFourOutputIndex ij) := by
    rw [eval_restrictTensor, eval_zornTensor]
    change _ = zorn ((canonicalSingularFour : Matrix (Fin 8) (Fin 4) F).mulVec x)
      (singularFourExteriorInput y - singularFourScalarInput (L y)) _
    rw [sub_eq_add_neg, ← neg_one_smul F (singularFourScalarInput (L y)),
      zorn_add_right, zorn_smul_right, singularFourScalar_pairing]
    have hZero : (Pi.single 0
        (dot x (L y)) : Vec 8 F) (singularFourOutputIndex ij) = 0 := by
      simp [singularFourOutputIndex_ne_zero ij]
    simp only [Pi.add_apply, Pi.smul_apply, hZero, smul_zero, add_zero]
    exact (singularFourExterior_pairing x y ij).symm
  let A := (Finset.univ \ S).filter fun i => a i ≠ 0 ∧ b i ≠ 0
  have hSpan (ij : AlternatingPair 4) :
      elementaryAlternating ij ∈ productSpan (fun i : A => a i.1) (fun i : A => b i.1) := by
    let o := singularFourOutputIndex ij
    have he : elementaryAlternating ij = ∑ i ∈ A, d.c i o • bilinearProduct (a i) (b i) := by
      apply LinearMap.ext
      intro x
      apply LinearMap.ext
      intro y
      change elementaryAlternating ij x y = bilinearEvaluation x y
        (∑ i ∈ A, d.c i o • bilinearProduct (a i) (b i))
      rw [hG, d.eval_eq, map_sum]
      simp only [map_smul, smul_eq_mul, bilinearEvaluation_apply, bilinearProduct_apply]
      have hsum : ∑ i ∈ A, d.c i o * (a i x * b i y) = ∑ i, d.c i o * (a i x * b i y) := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro i _ hi
        by_cases hiS : i ∈ S
        · have hb : b i y = 0 := hKill i hiS y
          simp [hb]
        · have hZero : a i = 0 ∨ b i = 0 := by
            by_cases ha : a i = 0
            · exact Or.inl ha
            · exact Or.inr ((by simpa [A, hiS] using hi : a i ≠ 0 → b i = 0) ha)
          rcases hZero with hz | hz <;> simp [hz]
      rw [hsum]
      apply Finset.sum_congr rfl
      intro i _
      change dot (d.a i) x * dot (d.b i) (G y) * d.c i o =
        d.c i o * (dot (d.a i) x * dot (d.b i) (G y))
      ring
    rw [he]
    let J := productSpan (fun i : A => a i.1) (fun i : A => b i.1)
    apply J.sum_mem
    intro i hi
    exact J.smul_mem _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
  have hA := exterior_four_length (fun i : A => a i.1) (fun i : A => b i.1)
    (fun i => (Finset.mem_filter.mp i.2).2.1) (fun i => (Finset.mem_filter.mp i.2).2.2) hSpan
  rw [Fintype.card_coe] at hA
  have hCard : A.card ≤ r - S.card := by
    have h := Finset.card_filter_le (Finset.univ \ S) (fun i => a i ≠ 0 ∧ b i ≠ 0)
    simpa [A, Finset.card_sdiff] using h
  omega

theorem canonicalSingularFour_lower [CharP F 2] :
    13 ≤ tensorRank (restrictTensor (zornTensor : Tensor 8 8 8 F) canonicalSingularFour) := by
  obtain ⟨d⟩ := rank_hasDecomposition
    (restrictTensor (zornTensor : Tensor 8 8 8 F) canonicalSingularFour)
  exact canonicalSingularFour_length d

end OctonionRank
